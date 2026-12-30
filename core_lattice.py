"""
Shared exact over-Z lattice primitives and matrix commitment implementations
for our paper strengthening and extending ePrint 2026/3573.

STRICT INVARIANTS:
  - ZERO mod-q clamping on any opening matrix Z or kernel matrix K.
  - All openings Z and kernel matrices K use exact arbitrary-precision Python
    integers (dtype=object) or Sage ZZ.
  - Commitments C live in Z_q; verification matrices V are tracked over Z and
    reduced mod q solely inside bit/gadget decompositions.
"""
import math
import numpy as np


def ceil_log(q):
    q = int(q)
    assert q >= 2
    return (q - 1).bit_length()


def ceil_log2_ratio(num, den):
    """Exact integer ceil(log2(max(1, num / den))) >= 0 (immune to IEEE-754 float overshoot)."""
    num, den = int(num), int(den)
    assert num >= 1 and den >= 1
    d = 0
    cur = den
    while cur < num:
        cur <<= 1
        d += 1
    return d


def maxabs_np(A):
    return max((abs(int(x)) for x in A.flat), default=0)


def discrete_gaussian_zz(rng, sigma, size=None, trials=12):
    """Independent integer Gaussian samples from D_{Z,sigma} with negligible tails.

    Uses exp(-pi*x^2/sigma^2) weights on [-12*sigma,+12*sigma], rather than
    rounding a continuous normal variable, which is not D_{Z,sigma}.
    """
    sigma = float(sigma)
    radius = max(1, int(math.ceil(trials * sigma)))
    support = np.arange(-radius, radius + 1, dtype=np.int64)
    weights = np.exp(-math.pi * (support.astype(float) ** 2) / (sigma * sigma))
    weights /= weights.sum()
    return rng.choice(support, size=size, p=weights).astype(np.int64)


def gadget_i64(n, m, q):
    """Gadget matrix G = [I_n (x) g^T | 0] in Z_q^{n x m}, requiring m >= n*ceil(log2 q)."""
    k = ceil_log(q)
    assert m >= n * k
    G = np.zeros((n, m), dtype=np.int64)
    for i in range(n):
        for t in range(k):
            G[i, i * k + t] = (1 << t) % q
    return G


def Ginv_pad_batch_i64(Mb, m, q):
    """Padded gadget decomposition G_n^{-1}: Mb (B, n, cols) -> binary (B, m, cols)."""
    B, n, cols = Mb.shape
    k = ceil_log(q)
    assert m >= n * k
    Mm = np.mod(Mb, q).astype(np.int64)
    out = np.zeros((B, m, cols), dtype=np.int64)
    for t in range(k):
        out[:, t:n * k:k, :] = (Mm >> t) & 1
    return out


def Ginv_pad_np(M, m, q):
    return Ginv_pad_batch_i64(M[None, :, :], m, q)[0]


def Ginv_unpad_i64(M, q):
    """Unpadded entrywise binary decomposition: M (r, c) -> binary (r*k, c)."""
    r, c = M.shape
    k = ceil_log(q)
    Mm = np.mod(M, q).astype(np.int64)
    out = np.zeros((r * k, c), dtype=np.int64)
    for t in range(k):
        out[t::k, :] = (Mm >> t) & 1
    return out


def bits_unpadded_np(V, q):
    """Unpadded column-major k-bit expansion bits_q(V): V (r, c) -> binary vector of length r*c*k."""
    k = ceil_log(q)
    Vm = np.array([[int(x) % q for x in row] for row in V], dtype=np.int64)
    arr = np.stack([(Vm >> t) & 1 for t in range(k)], axis=-1)
    return arr.transpose(1, 0, 2).reshape(-1).copy()


def build_gadget_kernel_S(n, m, q):
    """
    Full-rational-rank integer matrix S in Z^{m x m} with G*S == 0 (mod q),
    ||S||_inf <= 2, max column L1-norm <= ceil(log2 q) + 1, and det(S) = +/- q^n.
    Works for EVERY integer modulus q >= 2 and m >= n*ceil(log2 q) (including exact equality).
    """
    k = ceil_log(q)
    assert m >= n * k
    S = np.zeros((m, m), dtype=object)
    # 1D block S_1 in Z^{k x k}: columns 0..k-2 are (2, -1) pairs; last column is bits of q
    S1 = np.zeros((k, k), dtype=object)
    for j in range(k - 1):
        S1[j, j] = 2
        S1[j + 1, j] = -1
    if (q & (q - 1)) == 0:
        S1[k - 1, k - 1] = 2
    else:
        for t in range(k):
            S1[t, k - 1] = (q >> t) & 1
    for i in range(n):
        S[i * k:(i + 1) * k, i * k:(i + 1) * k] = S1
    for j in range(n * k, m):
        S[j, j] = 1
    return S


def make_J_i64(n, m, q, Lmat):
    """
    Binary matrix J_{Lmat} in {0,1}^{(Lmat*m^2) x (Lmat*k)} for Wee 2025a Lemma 9 / Lemma 5.
    Row L1-norm is <= 1 for power-of-2 q, and <= ceil(log2 q) for arbitrary q >= 2.
    """
    k = ceil_log(q)
    # Use object arithmetic for Ma @ GL before reducing mod q.  At q just below
    # 2^33 (e.g. q=8589934583), the int64 intermediate can hit -2^63 and
    # silently wrap EVEN THOUGH every final residue fits in int64.
    GL = np.kron(np.eye(Lmat, dtype=object), np.array([[(1 << t) % q for t in range(k)]], dtype=object))
    J = np.zeros((Lmat * m * m, Lmat * k), dtype=np.int64)
    for a in range(Lmat * m):
        j, r = divmod(a, m)
        Ma = np.zeros((n, Lmat), dtype=object)
        if r < n * k:
            i_row, t_bit = divmod(r, k)
            Ma[i_row, j] = (1 << t_bit) % q
        RHS = np.mod(Ma @ GL, q)
        J[a * m:(a + 1) * m, :] = Ginv_pad_batch_i64(RHS[None, :, :], m, q)[0]
    return J


class BatchedWeeLemma9:
    """Exact over-Z bottom-up evaluator of Wee 2025a App. C.2 Lemma 9 (Decomposed SIS)."""

    def __init__(self, n, m, q, R0=None, W0=None, R_mode="uniform", seed=1):
        self.n, self.m, self.q = int(n), int(m), int(q)
        self.k = ceil_log(q)
        self.L0 = 2 * self.m * self.m
        self.G = gadget_i64(self.n, self.m, self.q)
        rng = np.random.default_rng(int(seed))
        if R0 is not None:
            self.R0 = np.array(R0, dtype=np.int64).copy()
        elif R_mode == "uniform":
            self.R0 = rng.integers(0, q, size=(self.m, self.L0 * self.m), dtype=np.int64)
        elif R_mode == "zero":
            self.R0 = np.zeros((self.m, self.L0 * self.m), dtype=np.int64)
        else:
            self.R0 = discrete_gaussian_zz(rng, 1.5, size=(self.m, self.L0 * self.m))
        if W0 is not None:
            self.W0 = np.array(W0, dtype=np.int64).copy()
        else:
            self.W0 = rng.integers(0, q, size=(self.n, self.L0 * self.m), dtype=np.int64)
        self._J2 = make_J_i64(self.n, self.m, self.q, 2 * self.m)
        self._J2_obj = self._J2.astype(object)
        self._W0_blocks = np.ascontiguousarray(self.W0.reshape(self.n, self.L0, self.m).transpose(1, 0, 2))
        self._Xcache = {}
        self._Vcache = {2 * self.m: (-self.R0.astype(object)) @ self._J2_obj}

    def _get_X(self, Lmat):
        Lmat = int(Lmat)
        if Lmat not in self._Xcache:
            Vhalf = self.get_V(Lmat // 2)
            Vh_mod = np.array([[int(x) % self.q for x in row] for row in Vhalf], dtype=np.int64)
            self._Xcache[Lmat] = np.kron(np.eye(2, dtype=np.int64), Ginv_unpad_i64(Vh_mod, self.q)).astype(object)
        return self._Xcache[Lmat]

    def get_V(self, Lmat):
        Lmat = int(Lmat)
        if Lmat not in self._Vcache:
            X = self._get_X(Lmat)
            self._Vcache[Lmat] = self._Vcache[2 * self.m] @ X
        return self._Vcache[Lmat]

    def base_CZ_batch(self, Mb):
        B = Mb.shape[0]
        # Exact integer bound check: ||Z||_inf <= 1 + kappa * levels << 2^60, so int64 is exact over Z
        GinvB = Ginv_pad_batch_i64(Mb, self.m, self.q)
        bm_col = GinvB.transpose(0, 2, 1).reshape(B, self.L0)
        C = np.mod(np.tensordot(bm_col, self._W0_blocks, axes=(1, 0)), self.q)
        Z = (bm_col[:, :, None, None] * self._J2[None, None, :, :]).reshape(
            B, self.L0 * self._J2.shape[0], self._J2.shape[1]
        )
        return C, Z

    def comm_open_padded(self, Upad):
        n, m = self.n, self.m
        Lp = Upad.shape[1]
        base = 2 * m
        assert Lp >= base and (Lp // base) & ((Lp // base) - 1) == 0
        B0 = Lp // base
        # Guard strictly against int64 overflow before tree accumulation:
        assert 1 + self.k * B0.bit_length() < (1 << 50)
        Mleaf = Upad.reshape(n, B0, base).transpose(1, 0, 2).copy()
        C_cur, Z_cur = self.base_CZ_batch(Mleaf)
        s = 0
        while C_cur.shape[0] > 1:
            Lnext = base * (1 << (s + 1))
            Vh = self.get_V(Lnext // 2)
            Vh_mod = np.array([[int(x) % self.q for x in row] for row in Vh], dtype=np.int64)
            X_i64 = np.kron(np.eye(2, dtype=np.int64), Ginv_unpad_i64(Vh_mod, self.q))
            Ccat = np.concatenate([C_cur[0::2], C_cur[1::2]], axis=2)
            Cb, Zrec = self.base_CZ_batch(Ccat)
            Zmerged = np.concatenate([Z_cur[0::2], Z_cur[1::2]], axis=2)
            Z_cur = (Zrec @ X_i64) + Zmerged
            C_cur = Cb
            s += 1
        return C_cur[0], Z_cur[0].astype(object)


class DecomposedCommit:
    """
    Square-block Decomposed SIS matrix commitment (L >= 2m^2) strictly over Z.
    Supports configurable commitment width w_com (native m, width 2m, or legacy 4m).
    """

    def __init__(self, n, m, q, L, R_mode="uniform", seed=1, w_com=None, W0_override=None, R0_override=None):
        self.n, self.m, self.q, self.L = int(n), int(m), int(q), int(L)
        self.k = ceil_log(q)
        self.m_com = self.m
        self.m_g = self.n * self.k
        self.w_com = self.m if w_com is None else int(w_com)
        assert self.w_com >= self.m
        self.L0 = 2 * self.m * self.m
        assert self.L >= self.L0
        self.G_np = gadget_i64(self.n, self.m, self.q)
        self.G_tight = gadget_i64(self.n, self.m_g, self.q)
        rng = np.random.default_rng(seed + 123)
        self.W = rng.integers(0, q, size=(self.n, self.L * self.m), dtype=np.int64)
        if R_mode == "uniform":
            self.R = rng.integers(0, q, size=(self.m, self.L * self.m), dtype=np.int64)
        elif R_mode == "zero":
            self.R = np.zeros((self.m, self.L * self.m), dtype=np.int64)
        else:
            self.R = discrete_gaussian_zz(rng, 1.5, size=(self.m, self.L * self.m))
        if W0_override is not None:
            self.W[:, :self.L0 * self.m] = W0_override
        if R0_override is not None:
            self.R[:, :self.L0 * self.m] = R0_override
        self.W0 = self.W[:, :self.L0 * self.m].copy()
        self.R0 = self.R[:, :self.L0 * self.m].copy()
        self.lee = BatchedWeeLemma9(self.n, self.m, self.q, R0=self.R0, W0=self.W0, seed=seed)
        B = np.zeros((self.n, self.L * self.L * self.m), dtype=np.int64)
        for i in range(self.L):
            Wi = self.W[:, i * self.m:(i + 1) * self.m]
            B[:, i * self.L * self.m:(i + 1) * self.L * self.m] = np.mod(Wi.astype(object) @ self.R.astype(object), q)
            B[:, (i * self.L + i) * self.m:(i * self.L + i + 1) * self.m] += self.G_np
        self.B = np.mod(B, q)
        self.B_np = self.B
        self.R_np = self.R
        self.K_rows = self.L * self.L * self.m
        self.K_act = self.L0 * self.L0 * self.m
        self.act_idx = np.array(
            [(i * self.L + j) * self.m + r for i in range(self.L0) for j in range(self.L0) for r in range(self.m)],
            dtype=np.int64,
        )
        self.B_act = self.B[:, self.act_idx]
        self._Vcache = {}
        self._Vmod_cache = {}
        self._Ccache = {}

    def _Lp(self, N):
        Lp = 2 * self.m
        while Lp < N:
            Lp *= 2
        return Lp

    def Verm_Z(self, N):
        N = int(N)
        if N not in self._Vcache:
            Lp = self._Lp(N)
            Vw = self.lee.get_V(Lp)
            sel = [j * self.k for j in range(N)]
            pad_r = self.w_com - self.m
            if pad_r > 0:
                self._Vcache[N] = np.vstack([Vw[:, sel], np.zeros((pad_r, N), dtype=object)])
            else:
                self._Vcache[N] = Vw[:, sel].copy()
        return self._Vcache[N]

    def Verm(self, N):
        N = int(N)
        if N not in self._Vmod_cache:
            Vz = self.Verm_Z(N)
            self._Vmod_cache[N] = np.array([[int(x) % self.q for x in row] for row in Vz], dtype=np.int64)
        return self._Vmod_cache[N]

    def comm_batch(self, Mb):
        B, _, N = Mb.shape
        Lp = self._Lp(N)
        Upad = np.concatenate([np.mod(Mb, self.q).astype(np.int64), np.zeros((B, self.n, Lp - N), dtype=np.int64)], axis=2)
        base = 2 * self.m
        B0 = Lp // base
        Mleaf = Upad.reshape(B, self.n, B0, base).transpose(0, 2, 1, 3).reshape(B * B0, self.n, base)
        GinvB = Ginv_pad_batch_i64(Mleaf, self.m, self.q)
        bm = GinvB.transpose(0, 2, 1).reshape(B * B0, self.L0)
        C = np.mod(np.tensordot(bm, self.lee._W0_blocks, axes=(1, 0)), self.q).reshape(B, B0, self.n, self.m)
        while C.shape[1] > 1:
            Bn = C.shape[1] // 2
            Ccat = C.reshape(B, Bn, 2, self.n, self.m).transpose(0, 1, 3, 2, 4).reshape(B * Bn, self.n, 2 * self.m)
            GinvC = Ginv_pad_batch_i64(Ccat, self.m, self.q)
            bmC = GinvC.transpose(0, 2, 1).reshape(B * Bn, self.L0)
            C = np.mod(np.tensordot(bmC, self.lee._W0_blocks, axes=(1, 0)), self.q).reshape(B, Bn, self.n, self.m)
        pad_c = self.w_com - self.m
        if pad_c > 0:
            return np.concatenate([C[:, 0], np.zeros((B, self.n, pad_c), dtype=np.int64)], axis=2)
        return C[:, 0].copy()

    def Comm(self, M):
        key = M.tobytes()
        if key not in self._Ccache:
            self._Ccache[key] = self.comm_batch(M[None, :, :])[0]
        return self._Ccache[key]

    def Open_act(self, M):
        N = M.shape[1]
        Lp = self._Lp(N)
        Mpad = np.hstack([np.mod(M, self.q).astype(np.int64), np.zeros((self.n, Lp - N), dtype=np.int64)])
        _, Zw = self.lee.comm_open_padded(Mpad)
        sel = [j * self.k for j in range(N)]
        return -Zw[:, sel]

    def open_act_batch(self, Mb):
        return np.stack([self.Open_act(Mb[i]) for i in range(Mb.shape[0])])

    def expand_Z(self, Z_act):
        if self.K_act == self.K_rows:
            return Z_act.copy()
        Z_full = np.zeros((self.K_rows, Z_act.shape[1]), dtype=object)
        Z_full[self.act_idx, :] = Z_act
        return Z_full

    def Open(self, M):
        return self.expand_Z(self.Open_act(M))

    def B_mx(self, N):
        kappa = 1 if (self.q & (self.q - 1)) == 0 else self.k
        return 1 + kappa * ceil_log2_ratio(N, 2 * self.m_com)


class AMRRectangularCommit:
    """Direct rectangular matrix commitment on AMR DSample (t = 2*m_AMR*n_AMR) strictly over Z."""

    def __init__(self, k_rows, m_amr, q, t=None, R_mode="uniform", seed=1, w_com=None):
        self.n = int(k_rows)
        self.q = int(q)
        self.k = ceil_log(q)
        self.m = self.n * self.k
        self.m_g = self.m
        self.m_com = int(m_amr)
        self.w_com = self.m_com if w_com is None else int(w_com)
        assert self.w_com >= self.m_com
        self.L0 = 2 * self.m_com * self.m
        self.L = self.L0 if t is None else int(t)
        assert self.L >= self.L0
        self.G_np = gadget_i64(self.n, self.m, self.q)
        self.G_tight = self.G_np
        rng = np.random.default_rng(int(seed))
        self.A_blocks = [rng.integers(0, q, size=(self.n, self.m_com), dtype=np.int64) for _ in range(self.L)]
        if R_mode == "uniform":
            self.B_g = rng.integers(0, q, size=(self.m_com, self.L * self.m), dtype=np.int64)
        else:
            self.B_g = discrete_gaussian_zz(rng, 1.5, size=(self.m_com, self.L * self.m))
        B = np.zeros((self.n, self.L * self.L * self.m), dtype=np.int64)
        for i in range(self.L):
            chunk = np.mod(self.A_blocks[i].astype(object) @ self.B_g.astype(object), q)
            chunk[:, i * self.m:(i + 1) * self.m] = np.mod(chunk[:, i * self.m:(i + 1) * self.m] - self.G_np, q)
            B[:, i * self.L * self.m:(i + 1) * self.L * self.m] = chunk
        self.B = np.mod(B, q)
        self.B_np = self.B
        self.R_np = self.B_g
        self.K_rows = self.L * self.L * self.m
        self.K_act = self.L0 * self.L0 * self.m
        self.act_idx = np.array(
            [(i * self.L + j) * self.m + r for i in range(self.L0) for j in range(self.L0) for r in range(self.m)],
            dtype=np.int64,
        )
        self.B_act = self.B[:, self.act_idx]
        self._W0_blocks = np.stack(self.A_blocks[:self.L0])
        self._J2 = make_J_i64(self.n, self.m, self.q, 2 * self.m_com)
        self._J2_obj = self._J2.astype(object)
        self._Xcache = {}
        self._Vwee = {2 * self.m_com: self.B_g[:, :self.L0 * self.m].astype(object) @ self._J2_obj}
        self._Vmod_cache = {}
        self._Ccache = {}

    def _Lp(self, N):
        Lp = 2 * self.m_com
        while Lp < N:
            Lp *= 2
        return Lp

    def _get_X(self, Lmat):
        if Lmat not in self._Xcache:
            Vh = self._get_Vwee(Lmat // 2)
            Vh_mod = np.array([[int(x) % self.q for x in row] for row in Vh], dtype=np.int64)
            self._Xcache[Lmat] = np.kron(np.eye(2, dtype=np.int64), Ginv_unpad_i64(Vh_mod, self.q)).astype(object)
        return self._Xcache[Lmat]

    def _get_Vwee(self, Lmat):
        if Lmat not in self._Vwee:
            self._Vwee[Lmat] = self._Vwee[2 * self.m_com] @ self._get_X(Lmat)
        return self._Vwee[Lmat]

    def Verm_Z(self, N):
        Lp = self._Lp(int(N))
        Vw = self._get_Vwee(Lp)
        sel = [j * self.k for j in range(int(N))]
        pad = self.w_com - self.m_com
        return np.vstack([Vw[:, sel], np.zeros((pad, int(N)), dtype=object)]) if pad > 0 else Vw[:, sel].copy()

    def Verm(self, N):
        N = int(N)
        if N not in self._Vmod_cache:
            Vz = self.Verm_Z(N)
            self._Vmod_cache[N] = np.array([[int(x) % self.q for x in row] for row in Vz], dtype=np.int64)
        return self._Vmod_cache[N]

    def _base_CZ(self, Mb):
        B = Mb.shape[0]
        GinvB = Ginv_pad_batch_i64(Mb, self.m, self.q)
        bm = GinvB.transpose(0, 2, 1).reshape(B, self.L0)
        C = np.mod(np.tensordot(bm, self._W0_blocks, axes=(1, 0)), self.q)
        Z = (bm[:, :, None, None] * self._J2[None, None, :, :]).reshape(
            B, self.L0 * self._J2.shape[0], self._J2.shape[1]
        )
        return C, Z

    def comm_batch(self, Mb):
        B, _, N = Mb.shape
        Lp = self._Lp(N)
        Upad = np.concatenate([np.mod(Mb, self.q).astype(np.int64), np.zeros((B, self.n, Lp - N), dtype=np.int64)], axis=2)
        base = 2 * self.m_com
        B0 = Lp // base
        Mleaf = Upad.reshape(B, self.n, B0, base).transpose(0, 2, 1, 3).reshape(B * B0, self.n, base)
        C, _ = self._base_CZ(Mleaf)
        C = C.reshape(B, B0, self.n, self.m_com)
        while C.shape[1] > 1:
            Bn = C.shape[1] // 2
            Ccat = C.reshape(B, Bn, 2, self.n, self.m_com).transpose(0, 1, 3, 2, 4).reshape(B * Bn, self.n, 2 * self.m_com)
            C, _ = self._base_CZ(Ccat)
            C = C.reshape(B, Bn, self.n, self.m_com)
        pad = self.w_com - self.m_com
        return np.concatenate([C[:, 0], np.zeros((B, self.n, pad), dtype=np.int64)], axis=2) if pad > 0 else C[:, 0].copy()

    def Comm(self, M):
        key = M.tobytes()
        if key not in self._Ccache:
            self._Ccache[key] = self.comm_batch(M[None, :, :])[0]
        return self._Ccache[key]

    def Open_act(self, M):
        N = M.shape[1]
        Lp = self._Lp(N)
        Upad = np.hstack([np.mod(M, self.q).astype(np.int64), np.zeros((self.n, Lp - N), dtype=np.int64)])
        base = 2 * self.m_com
        B0 = Lp // base
        assert 1 + self.k * B0.bit_length() < (1 << 50)
        Mleaf = Upad.reshape(self.n, B0, base).transpose(1, 0, 2)
        C_cur, Z_cur = self._base_CZ(Mleaf)
        s = 0
        while C_cur.shape[0] > 1:
            Lnext = base * (1 << (s + 1))
            Vh = self._get_Vwee(Lnext // 2)
            Vh_mod = np.array([[int(x) % self.q for x in row] for row in Vh], dtype=np.int64)
            X_i64 = np.kron(np.eye(2, dtype=np.int64), Ginv_unpad_i64(Vh_mod, self.q))
            Ccat = np.concatenate([C_cur[0::2], C_cur[1::2]], axis=2)
            Cb, Zrec = self._base_CZ(Ccat)
            Zmerged = np.concatenate([Z_cur[0::2], Z_cur[1::2]], axis=2)
            Z_cur = (Zrec @ X_i64) + Zmerged
            C_cur = Cb
            s += 1
        sel = [j * self.k for j in range(N)]
        return Z_cur[0][:, sel].astype(object)

    def open_act_batch(self, Mb):
        return np.stack([self.Open_act(Mb[i]) for i in range(Mb.shape[0])])

    def expand_Z(self, Z_act):
        if self.K_act == self.K_rows:
            return Z_act.copy()
        Z_full = np.zeros((self.K_rows, Z_act.shape[1]), dtype=object)
        Z_full[self.act_idx, :] = Z_act
        return Z_full

    def Open(self, M):
        return self.expand_Z(self.Open_act(M))

    def B_mx(self, N):
        kappa = 1 if (self.q & (self.q - 1)) == 0 else self.k
        return 1 + kappa * ceil_log2_ratio(N, 2 * self.m_com)


def _snf_solve_and_kernel_mod_q(B_np, q):
    """
    Exact over-Z Smith Normal Form solver for arbitrary prime or composite modulus q >= 2.
    Checks surjectivity of B over Z_q^n (SNF([B | q I_n]) == [I_n | 0]), and returns:
      - B_pinv: integer matrix in Z^{m x n} with B * B_pinv == I_n (mod q)
      - IL: LLL-reduced IntegerLattice basis for Lambda^perp_q(B) = {x in Z^m : B x == 0 (mod q)}
    Returns (None, None) if B does not surject onto Z_q^n.
    """
    from sage.all import ZZ, matrix, identity_matrix
    from sage.modules.free_module_integer import IntegerLattice

    n, m = B_np.shape
    M = matrix(ZZ, [[int(x) for x in row] for row in B_np]).augment(int(q) * identity_matrix(ZZ, n))
    D, U, V = M.smith_form()
    if any(int(D[i, i]) != 1 for i in range(n)):
        return None, None
    # U * [B | q I_n] * V == [I_n | 0] => [B | q I_n] * (V[:, :n] * U) == I_n over Z
    VU = V.matrix_from_columns(range(n)) * U
    B_pinv = np.array([[int(VU[r, c]) % int(q) for c in range(n)] for r in range(m)], dtype=object)
    # Exact kernel over Z: top m rows of V[:, n:] span Lambda^perp_q(B) over Z
    K_cols = V.matrix_from_rows_and_columns(range(m), range(n, m + n))
    Lred = K_cols.transpose().hermite_form(include_zero_rows=False).LLL()
    IL = IntegerLattice(Lred, lll_reduce=True)
    return B_pinv, IL


class SuccinctWeeLemma5:
    """Direct Wee 2025a Lemma 5 matrix commitment on uniform-B succinct SIS/LWE over Z (all q >= 2)."""

    def __init__(self, n, m, q, seed=1, w_com=None):
        from sage.all import ZZ, vector

        self.n, self.m, self.q = int(n), int(m), int(q)
        self.k = ceil_log(q)
        self.m_com = self.m
        self.m_g = self.n * self.k
        self.w_com = self.m if w_com is None else int(w_com)
        assert self.w_com >= self.m
        self.L0 = 2 * self.m * self.m
        self.L = self.L0
        self.G_np = gadget_i64(self.n, self.m, self.q)
        self.G_tight = gadget_i64(self.n, self.m_g, self.q)
        rng = np.random.default_rng(int(seed))
        while True:
            B_try = rng.integers(0, q, size=(self.n, self.m), dtype=np.int64)
            B_pinv, IL = _snf_solve_and_kernel_mod_q(B_try, self.q)
            if B_pinv is not None:
                break
        self.B = B_try
        self.B_np = self.B
        self.W = rng.integers(0, q, size=(self.L0 * self.n, self.m), dtype=np.int64)
        self.T_bot = discrete_gaussian_zz(rng, 1.5, size=(self.m, self.L0 * self.m))
        T_top_blocks = []
        for i in range(self.L0):
            Wi = self.W[i * self.n:(i + 1) * self.n, :]
            rhs = np.mod(-(Wi.astype(object) @ self.T_bot.astype(object)), q)
            rhs[:, i * self.m:(i + 1) * self.m] = np.mod(rhs[:, i * self.m:(i + 1) * self.m] + self.G_np, q)
            P_part = np.mod(B_pinv @ rhs.astype(object), self.q)
            Ti = np.zeros((self.m, self.L0 * self.m), dtype=np.int64)
            for col in range(self.L0 * self.m):
                v = vector(ZZ, [int(P_part[r, col]) for r in range(self.m)])
                diff = v - IL.approximate_closest_vector(v)
                Ti[:, col] = [int(x) for x in diff]
            assert np.array_equal(np.mod(self.B @ Ti, self.q), np.mod(rhs, self.q))
            T_top_blocks.append(Ti)
        self.T_top = np.stack(T_top_blocks)
        self.R_np = self.T_bot
        self.K_rows = self.m
        self.K_act = self.m
        self.act_idx = np.arange(self.m, dtype=np.int64)
        self.B_act = self.B
        self._W0_blocks = np.ascontiguousarray(self.W.reshape(self.L0, self.n, self.m))
        self._J2 = make_J_i64(self.n, self.m, self.q, 2 * self.m)
        self._J2_obj = self._J2.astype(object)
        self._T_top_J = np.matmul(self.T_top, self._J2[None, :, :])
        self._max_base_row_l1 = int(self.L0 * np.max(np.sum(np.abs(self._T_top_J), axis=2)))
        self._Xcache = {}
        self._Vwee = {2 * self.m: self.T_bot.astype(object) @ self._J2_obj}
        self._Vmod_cache = {}
        self._Ccache = {}

    def _Lp(self, N):
        Lp = 2 * self.m
        while Lp < N:
            Lp *= 2
        return Lp

    def _get_X(self, Lmat):
        if Lmat not in self._Xcache:
            Vh = self._get_Vwee(Lmat // 2)
            Vh_mod = np.array([[int(x) % self.q for x in row] for row in Vh], dtype=np.int64)
            self._Xcache[Lmat] = np.kron(np.eye(2, dtype=np.int64), Ginv_unpad_i64(Vh_mod, self.q)).astype(object)
        return self._Xcache[Lmat]

    def _get_Vwee(self, Lmat):
        if Lmat not in self._Vwee:
            self._Vwee[Lmat] = self._Vwee[2 * self.m] @ self._get_X(Lmat)
        return self._Vwee[Lmat]

    def Verm_Z(self, N):
        Lp = self._Lp(int(N))
        Vw = self._get_Vwee(Lp)
        sel = [j * self.k for j in range(int(N))]
        pad = self.w_com - self.m
        return np.vstack([Vw[:, sel], np.zeros((pad, int(N)), dtype=object)]) if pad > 0 else Vw[:, sel].copy()

    def Verm(self, N):
        N = int(N)
        if N not in self._Vmod_cache:
            Vz = self.Verm_Z(N)
            self._Vmod_cache[N] = np.array([[int(x) % self.q for x in row] for row in Vz], dtype=np.int64)
        return self._Vmod_cache[N]

    def _base_CZ(self, Mb, need_Z=True):
        B = Mb.shape[0]
        GinvB = Ginv_pad_batch_i64(Mb, self.m, self.q)
        bm = GinvB.transpose(0, 2, 1).reshape(B, self.L0)
        C = np.mod(np.tensordot(bm, self._W0_blocks, axes=(1, 0)), self.q)
        if not need_Z:
            return C, None
        Z = np.tensordot(bm, self._T_top_J, axes=(1, 0))
        return C, Z

    def comm_batch(self, Mb):
        B, _, N = Mb.shape
        Lp = self._Lp(N)
        Upad = np.concatenate([np.mod(Mb, self.q).astype(np.int64), np.zeros((B, self.n, Lp - N), dtype=np.int64)], axis=2)
        base = 2 * self.m
        B0 = Lp // base
        Mleaf = Upad.reshape(B, self.n, B0, base).transpose(0, 2, 1, 3).reshape(B * B0, self.n, base)
        C, _ = self._base_CZ(Mleaf, need_Z=False)
        C = C.reshape(B, B0, self.n, self.m)
        while C.shape[1] > 1:
            Bn = C.shape[1] // 2
            Ccat = C.reshape(B, Bn, 2, self.n, self.m).transpose(0, 1, 3, 2, 4).reshape(B * Bn, self.n, 2 * self.m)
            C, _ = self._base_CZ(Ccat, need_Z=False)
            C = C.reshape(B, Bn, self.n, self.m)
        pad = self.w_com - self.m
        return np.concatenate([C[:, 0], np.zeros((B, self.n, pad), dtype=np.int64)], axis=2) if pad > 0 else C[:, 0].copy()

    def Comm(self, M):
        key = M.tobytes()
        if key not in self._Ccache:
            self._Ccache[key] = self.comm_batch(M[None, :, :])[0]
        return self._Ccache[key]

    def Open_act(self, M):
        N = M.shape[1]
        Lp = self._Lp(N)
        Upad = np.hstack([np.mod(M, self.q).astype(np.int64), np.zeros((self.n, Lp - N), dtype=np.int64)])
        base = 2 * self.m
        B0 = Lp // base
        assert self._max_base_row_l1 * (1 + B0.bit_length()) < (1 << 50)
        Mleaf = Upad.reshape(self.n, B0, base).transpose(1, 0, 2)
        C_cur, Z_cur = self._base_CZ(Mleaf, need_Z=True)
        s = 0
        while C_cur.shape[0] > 1:
            Lnext = base * (1 << (s + 1))
            Vh = self._get_Vwee(Lnext // 2)
            Vh_mod = np.array([[int(x) % self.q for x in row] for row in Vh], dtype=np.int64)
            X_i64 = np.kron(np.eye(2, dtype=np.int64), Ginv_unpad_i64(Vh_mod, self.q))
            Ccat = np.concatenate([C_cur[0::2], C_cur[1::2]], axis=2)
            Cb, Zrec = self._base_CZ(Ccat, need_Z=True)
            Zmerged = np.concatenate([Z_cur[0::2], Z_cur[1::2]], axis=2)
            Z_cur = (Zrec @ X_i64) + Zmerged
            C_cur = Cb
            s += 1
        sel = [j * self.k for j in range(N)]
        return -Z_cur[0][:, sel].astype(object)

    def open_act_batch(self, Mb):
        return np.stack([self.Open_act(Mb[i]) for i in range(Mb.shape[0])])

    def expand_Z(self, Z_act):
        return Z_act.copy()

    def Open(self, M):
        return self.Open_act(M)

    def B_mx(self, N):
        kappa = 1 if (self.q & (self.q - 1)) == 0 else self.k
        B_T = max(maxabs_np(self.T_top), maxabs_np(self.T_bot))
        # Succinct T_top uses the padded gadget width m, not only m_g = n*k.
        base_f = B_T * (self.L0 ** 2) * self.m * kappa
        return base_f * (1 + ceil_log2_ratio(N, 2 * self.m_com))
