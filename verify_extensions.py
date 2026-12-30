"""
Over-Z verification of block-count compression & algebraic extensions:
  1. Delta=1 pass-through compression + large-radix base-b decomposition
     lowering Decomposed SIS threshold to L0 = r*n*(m+1) (uniform R);
  2. Narrow-W Uniform-B Succinct Lemma 5 (k_W=1, Delta=1, r=2 => ell = 4n);
  3. Native Module/Ring-Decomposed SIS over R_q = Z_q[X]/(X^d+1) with block
     threshold L0 = 2*m_r^2 (independent of ring degree d) and exact negacyclic
     phi-embedding into the integer Definition 3.1 / Theorem 3.4 interface.
"""
import math
import os
import sys
import time
import numpy as np
from sage.all import ZZ, QQ, matrix, vector, PolynomialRing

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from core_lattice import (
    ceil_log, ceil_log2_ratio, gadget_i64, Ginv_pad_batch_i64, Ginv_unpad_i64, make_J_i64,
    maxabs_np, build_gadget_kernel_S, _snf_solve_and_kernel_mod_q, discrete_gaussian_zz
)


def base_b_decomp(M, q, b, r):
    n, L_base = M.shape
    Mm = np.mod(M, q).astype(object)
    digits = []
    for j in range(L_base):
        for i in range(n):
            v = int(Mm[i, j])
            for _ in range(r):
                digits.append(v % b)
                v //= b
            assert v == 0
    return digits


def kappa_base_b(q, b, r):
    """Exact row-sparsity constant for the radix-r base-b gadget matrix.

    A row of J^(b) exposes one fixed bit-position of each value
    (b^t * 2^tau) mod q.  kappa_q,b is NOT determined by q alone:
    at q = 2^k it is one exactly for a dyadic radix b = 2^d.
    """
    k = ceil_log(q)
    # Count a FIXED bit position across the shifted values, rather than
    # taking max Hamming weight independently for each value.
    return max(
        sum(((pow(b, t, q) * (1 << tau)) % q) >> omega & 1 for tau in range(k))
        for t in range(r)
        for omega in range(k)
    )


def make_J_base_b(n, m, q, L_base, b, r):
    k = ceil_log(q)
    L0 = L_base * n * r
    # Exact object arithmetic before reduction avoids int64 overflow at
    # power-of-two moduli q >= 2^30, just as in make_J_i64.
    GL = np.kron(np.eye(L_base, dtype=object), np.array([[(1 << t) % q for t in range(k)]], dtype=object))
    J = np.zeros((L0 * m, L_base * k), dtype=np.int64)
    a = 0
    for j in range(L_base):
        for i in range(n):
            for t in range(r):
                Ma = np.zeros((n, L_base), dtype=object)
                Ma[i, j] = pow(b, t, q)
                RHS = np.mod(Ma @ GL, q)
                J[a * m:(a + 1) * m, :] = Ginv_pad_batch_i64(RHS[None, :, :], m, q)[0]
                a += 1
    return J


def check_delta1_base_b_decomposed(n, m, q, r, Delta=1, N=19, seed=1):
    k = ceil_log(q)
    b = int(math.ceil(q ** (1.0 / r)))
    while b ** r < q:
        b += 1
    kappa = kappa_base_b(q, b, r)
    L_base = m + Delta
    L0 = r * n * L_base
    G = gadget_i64(n, m, q)
    rng = np.random.default_rng(seed)
    W0 = rng.integers(0, q, size=(n, L0 * m), dtype=np.int64)
    R0 = rng.integers(0, q, size=(m, L0 * m), dtype=np.int64)
    B0 = np.zeros((n, L0 * L0 * m), dtype=np.int64)
    for i in range(L0):
        Wi = W0[:, i * m:(i + 1) * m]
        blk = np.mod(Wi.astype(object) @ R0.astype(object), q)
        blk[:, i * m:(i + 1) * m] = np.mod(blk[:, i * m:(i + 1) * m] + G, q)
        B0[:, i * L0 * m:(i + 1) * L0 * m] = blk
    J = make_J_base_b(n, m, q, L_base, b, r)
    measured_kappa = int(np.max(np.sum(np.abs(J), axis=1)))
    assert measured_kappa <= kappa, (q, b, measured_kappa, kappa)
    V_base = (-R0.astype(object)) @ J.astype(object)

    def base_CZ(M_block):
        x = np.array(base_b_decomp(M_block, q, b, r), dtype=object)
        C = np.zeros((n, m), dtype=np.int64)
        for idx, xi in enumerate(x):
            if xi:
                C = np.mod(C + int(xi) * W0[:, idx * m:(idx + 1) * m], q)
        Z = (x[:, None, None] * J.astype(object)[None, :, :]).reshape(L0 * L0 * m, L_base * k)
        return C, Z

    M = rng.integers(0, q, size=(n, N), dtype=np.int64)
    C_mat = M.copy()
    V_mat = np.eye(N, dtype=object)
    Z_mat = np.zeros((L0 * L0 * m, N), dtype=object)
    # Boundary case N < m_com: no compression round runs, but the LMC width
    # must nevertheless be padded to m_com columns/rows.
    if N < m:
        C_mat = np.hstack([C_mat, np.zeros((n, m - N), dtype=np.int64)])
        V_mat = np.vstack([V_mat, np.zeros((m - N, N), dtype=object)])
    rounds = 0
    c_max_thm = (2 * m) // Delta + 2
    while C_mat.shape[1] > m:
        Wc = C_mat.shape[1]
        if Wc < L_base:
            pad = L_base - Wc
            C_mat = np.hstack([C_mat, np.zeros((n, pad), dtype=np.int64)])
            V_mat = np.vstack([V_mat, np.zeros((pad, N), dtype=object)])
            Wc = L_base
        ng, rem = Wc // L_base, Wc % L_base
        col_hits = np.zeros(N, dtype=int)
        new_Cs, new_Vs = [], []
        for g in range(ng):
            Cg, Zg = base_CZ(C_mat[:, g * L_base:(g + 1) * L_base])
            new_Cs.append(Cg)
            Vg = V_mat[g * L_base:(g + 1) * L_base, :]
            col_hits += np.any(Vg != 0, axis=0)
            Vg_mod = np.array([[int(x) % q for x in row] for row in Vg], dtype=np.int64)
            Xg = Ginv_unpad_i64(Vg_mod, q).astype(object)
            new_Vs.append(V_base @ Xg)
            Z_mat = Z_mat + (Zg @ Xg)
        assert int(np.max(col_hits)) <= c_max_thm
        if rem > 0:
            new_Cs.append(C_mat[:, ng * L_base:])
            new_Vs.append(V_mat[ng * L_base:, :])
        C_mat = np.hstack(new_Cs)
        V_mat = np.vstack(new_Vs)
        rounds += 1
    Z_out = -Z_mat
    R_thm = math.ceil(((m + Delta) / Delta) * math.log(max(1, N - m))) + 2
    B_thm = c_max_thm * (b - 1) * kappa * R_thm
    zmax = maxabs_np(Z_out)
    assert rounds <= R_thm, f"rounds={rounds} > R_thm={R_thm}"
    assert zmax <= B_thm, f"||Z||_inf={zmax} > B_thm={B_thm}"
    assert C_mat.shape == (n, m) and V_mat.shape == (m, N)
    assert np.array_equal(np.mod(C_mat.astype(object) @ V_mat, q), np.mod(M.astype(object) + B0.astype(object) @ Z_out, q))
    print(f"[PASS] Decomposed Delta={Delta} base-b (n={n},m={m},q={q:2d},r={r},b={b},N={N:3d}): L0={L0:2d} (vs 2m^2={2*m*m:2d}), rds={rounds:2d}<={R_thm:2d}, kappa_q,b={kappa}, ||Z||_inf={zmax}<={B_thm}")


def check_narrow_succinct(n, m, q, k_W=1, r=2, seed=7):
    k = ceil_log(q)
    b = int(math.ceil(q ** (1.0 / r)))
    while b ** r < q:
        b += 1
    L_base = k_W + 1
    L0 = r * n * L_base
    G = gadget_i64(n, m, q)
    rng = np.random.default_rng(seed)
    while True:
        B = rng.integers(0, q, size=(n, m), dtype=np.int64)
        B_pinv, IL = _snf_solve_and_kernel_mod_q(B, q)
        if B_pinv is not None:
            break
    W = rng.integers(0, q, size=(L0 * n, k_W), dtype=np.int64)
    T_bot = discrete_gaussian_zz(rng, 1.5, size=(k_W, L0 * m))
    T_top_blocks = []
    for i in range(L0):
        Wi = W[i * n:(i + 1) * n, :]
        rhs = np.mod(-(Wi.astype(object) @ T_bot.astype(object)), q)
        rhs[:, i * m:(i + 1) * m] = np.mod(rhs[:, i * m:(i + 1) * m] + G, q)
        P_part = np.mod(B_pinv @ rhs.astype(object), q)
        Ti = np.zeros((m, L0 * m), dtype=np.int64)
        for col in range(L0 * m):
            v = vector(ZZ, [int(P_part[rw, col]) for rw in range(m)])
            diff = v - IL.approximate_closest_vector(v)
            Ti[:, col] = [int(x) for x in diff]
        assert np.array_equal(np.mod(B @ Ti, q), np.mod(rhs, q))
        T_top_blocks.append(Ti)
    T_top = np.stack(T_top_blocks)
    J = make_J_base_b(n, m, q, L_base, b, r)
    V_base = T_bot.astype(object) @ J.astype(object)

    def base_CZ(M_block):
        x = base_b_decomp(M_block, q, b, r)
        C = np.zeros((n, k_W), dtype=object)
        Z = np.zeros((m, L_base * k), dtype=object)
        for i, xi in enumerate(x):
            C = C + xi * W[i * n:(i + 1) * n, :].astype(object)
            Z = Z + xi * (T_top[i].astype(object) @ J.astype(object))
        return np.mod(C, q).astype(np.int64), Z

    N = 15
    M = rng.integers(0, q, size=(n, N), dtype=np.int64)
    C_mat = M.copy()
    V_mat = np.eye(N, dtype=object)
    Z_mat = np.zeros((m, N), dtype=object)
    rounds = 0
    while C_mat.shape[1] > k_W:
        Wc = C_mat.shape[1]
        ng, rem = Wc // L_base, Wc % L_base
        new_Cs, new_Vs = [], []
        for g in range(ng):
            Cg, Zg = base_CZ(C_mat[:, g * L_base:(g + 1) * L_base])
            new_Cs.append(Cg)
            Vg = V_mat[g * L_base:(g + 1) * L_base, :]
            Vg_mod = np.array([[int(x) % q for x in row] for row in Vg], dtype=np.int64)
            Xg = Ginv_unpad_i64(Vg_mod, q).astype(object)
            new_Vs.append(V_base @ Xg)
            Z_mat = Z_mat + (Zg @ Xg)
        if rem > 0:
            new_Cs.append(C_mat[:, ng * L_base:])
            new_Vs.append(V_mat[ng * L_base:, :])
        C_mat = np.hstack(new_Cs)
        V_mat = np.vstack(new_Vs)
        rounds += 1
    Z_out = -Z_mat
    kappa_qb = kappa_base_b(q, b, r)
    B_T = max(maxabs_np(T_top), maxabs_np(T_bot))
    c_max_thm = 2 * k_W + 2  # Delta = 1
    R_thm = math.ceil((k_W + 1) * math.log(max(1, N - k_W))) + 2
    B_thm = c_max_thm * R_thm * (L0 ** 2) * m * (b - 1) * kappa_qb * B_T
    zmax = maxabs_np(Z_out)
    assert rounds <= R_thm, f"rounds={rounds} > R_thm={R_thm}"
    assert zmax <= B_thm, f"||Z||_inf={zmax} > B_thm={B_thm}"
    assert C_mat.shape == (n, k_W) and V_mat.shape == (k_W, N)
    assert np.array_equal(np.mod(C_mat.astype(object) @ V_mat, q), np.mod(M.astype(object) + B.astype(object) @ Z_out, q))
    print(f"[PASS] Narrow-W Succinct Lem 5 (n={n},m={m},q={q:2d},k_W={k_W},r={r},b={b}): ell={L0}=4n (vs 2m^2={2*m*m}), N={N}->k_W in {rounds}<={R_thm} rds, ||Z||_inf={zmax}<={B_thm}")


def poly_to_mat_Z(mat_R, d, q, reduce_q=True):
    rR, cR = len(mat_R), len(mat_R[0])
    out = np.zeros((rR * d, cR * d), dtype=object)
    for i in range(rR):
        for j in range(cR):
            cs = [int(c) for c in mat_R[i][j].list()]
            cs += [0] * (d - len(cs))
            for col in range(d):
                for row in range(d):
                    idx = (row - col) % d
                    sgn = -1 if row < col else 1
                    val = sgn * cs[idx]
                    out[i * d + row, j * d + col] = (val % q) if reduce_q else val
    return out


def check_module_decomposed_phi(d, n_r, m_r, q, mult=1, seed=11):
    k = ceil_log(q)
    kappa = 1 if (q & (q - 1)) == 0 else k
    L0 = 2 * m_r * m_r
    rng = np.random.default_rng(seed)
    PR = PolynomialRing(ZZ, 'X')
    X = PR.gen()
    mod_poly = X ** d + 1

    def rp(): return PR([int(c) for c in rng.integers(0, q, size=d)])
    def pm(p):
        r = p % mod_poly
        return PR([int(c) % q for c in r.list()])

    def mm(A, B, modq=True):
        rA, cA, cB = len(A), len(A[0]), len(B[0])
        out = [[PR(0) for _ in range(cB)] for _ in range(rA)]
        for i in range(rA):
            for l in range(cA):
                if A[i][l] == 0:
                    continue
                for j in range(cB):
                    if B[l][j] == 0:
                        continue
                    out[i][j] += A[i][l] * B[l][j]
        return [[pm(out[i][j]) if modq else (out[i][j] % mod_poly) for j in range(cB)] for i in range(rA)]

    def ginv_R(mat_R, pad_m=None):
        rR, cR = len(mat_R), len(mat_R[0])
        out_rows = rR * k if pad_m is None else pad_m
        out = [[PR(0) for _ in range(cR)] for _ in range(out_rows)]
        for j in range(cR):
            for i in range(rR):
                cs = [int(c) % q for c in (mat_R[i][j] % mod_poly).list()]
                cs += [0] * (d - len(cs))
                for t in range(k):
                    out[i * k + t][j] = PR([(cs[idx] >> t) & 1 for idx in range(d)])
        return out

    GR = [[PR(0) for _ in range(m_r)] for _ in range(n_r)]
    for i in range(n_r):
        for t in range(k):
            GR[i][i * k + t] = PR(1 << t)
    W0 = [[rp() for _ in range(L0 * m_r)] for _ in range(n_r)]
    R0 = [[rp() for _ in range(L0 * m_r)] for _ in range(m_r)]
    B0 = [[PR(0) for _ in range(L0 * L0 * m_r)] for _ in range(n_r)]
    for i in range(L0):
        Wi = [row[i * m_r:(i + 1) * m_r] for row in W0]
        prod = mm(Wi, R0, True)
        for r in range(n_r):
            for c in range(L0 * m_r):
                B0[r][i * L0 * m_r + c] = prod[r][c]
            for c in range(m_r):
                B0[r][(i * L0 + i) * m_r + c] = pm(B0[r][(i * L0 + i) * m_r + c] + GR[r][c])

    base_w = 2 * m_r
    J_int = make_J_i64(n_r, m_r, q, base_w)
    J_R = [[PR(int(J_int[r, c])) for c in range(base_w * k)] for r in range(L0 * m_r)]
    V_cache = {base_w: mm([[-p for p in row] for row in R0], J_R, modq=False)}

    def get_V_R(Lp):
        if Lp not in V_cache:
            Vh = get_V_R(Lp // 2)
            Xh = ginv_R(Vh)
            rX, cX = len(Xh), len(Xh[0])
            Xfull = [[PR(0) for _ in range(2 * cX)] for _ in range(2 * rX)]
            for r in range(rX):
                for c in range(cX):
                    Xfull[r][c] = Xh[r][c]
                    Xfull[rX + r][cX + c] = Xh[r][c]
            V_cache[Lp] = mm(V_cache[base_w], Xfull, modq=False)
        return V_cache[Lp]

    def base_CZ(M_R):
        GinvM = ginv_R(M_R, pad_m=m_r)
        x_vec = [GinvM[r][c] for c in range(base_w) for r in range(m_r)]
        C_R = [[PR(0) for _ in range(m_r)] for _ in range(n_r)]
        for a in range(L0):
            for r in range(n_r):
                for c in range(m_r):
                    C_R[r][c] = pm(C_R[r][c] + x_vec[a] * W0[r][a * m_r + c])
        Z_R = [[PR(0) for _ in range(base_w * k)] for _ in range(L0 * L0 * m_r)]
        for a in range(L0):
            for r in range(L0 * m_r):
                for c in range(base_w * k):
                    if J_int[r, c]:
                        Z_R[a * L0 * m_r + r][c] = (x_vec[a] * PR(int(J_int[r, c]))) % mod_poly
        return C_R, Z_R

    def rec_CZ(M_R):
        Lp = len(M_R[0])
        if Lp == base_w:
            return base_CZ(M_R)
        half = Lp // 2
        C0, Z0 = rec_CZ([row[:half] for row in M_R])
        C1, Z1 = rec_CZ([row[half:] for row in M_R])
        Cp, Zp = base_CZ([C0[r] + C1[r] for r in range(n_r)])
        Xh = ginv_R(get_V_R(half))
        rX, cX = len(Xh), len(Xh[0])
        Xfull = [[PR(0) for _ in range(2 * cX)] for _ in range(2 * rX)]
        for r in range(rX):
            for c in range(cX):
                Xfull[r][c] = Xh[r][c]
                Xfull[rX + r][cX + c] = Xh[r][c]
        Zmul = mm(Zp, Xfull, modq=False)
        Ztot = [[(Zmul[r][c] + (Z0[r][c] if c < cX else Z1[r][c - cX])) % mod_poly for c in range(2 * cX)] for r in range(len(Z0))]
        return Cp, Ztot

    N = base_w * mult
    M_Z = rng.integers(0, q, size=(n_r * d, N), dtype=np.int64).astype(object)
    M_R = [[PR([int(M_Z[i * d + r, j]) for r in range(d)]) for j in range(N)] for i in range(n_r)]
    C_R, Z_R = rec_CZ(M_R)
    V_R = get_V_R(N)
    sel_R = [j * k for j in range(N)]
    V_R_sel = [[V_R[r][c] for c in sel_R] for r in range(m_r)]
    Z_R_sel = [[-Z_R[r][c] for c in sel_R] for r in range(L0 * L0 * m_r)]
    phi_B = poly_to_mat_Z(B0, d, q, reduce_q=True)
    phi_C = poly_to_mat_Z(C_R, d, q, reduce_q=True)
    phi_V = poly_to_mat_Z(V_R_sel, d, q, reduce_q=False)[:, [j * d for j in range(N)]]
    phi_Z = poly_to_mat_Z(Z_R_sel, d, q, reduce_q=False)[:, [j * d for j in range(N)]]
    assert np.array_equal(np.mod(phi_C @ phi_V, q), np.mod(M_Z + phi_B @ phi_Z, q))
    lvls = ceil_log2_ratio(N, base_w)
    B_thm = 1 + d * kappa * lvls
    zmax = maxabs_np(phi_Z)
    assert zmax <= B_thm, f"||phi(Z)||_inf={zmax} > B_thm={B_thm}"
    print(f"[PASS] Module-Decomposed via phi (R_q=Z_{q}[X]/(X^{d}+1), m_r={m_r}, N={N:2d}, L0={L0:2d} indep. of d): ||phi(Z)||_inf={zmax}<={B_thm}")


class ModuleDecomposedCommitD2:
    """
    Fast vectorized Module-Decomposed SIS LMC over R_q = Z_q[X]/(X^2+1) (d=2, n_r=1, m_r=1, q=2)
    plugging directly into DirectBilinearAttack via negacyclic phi-embedding (Theorem 5.8).
    """

    def __init__(self, seed=5):
        self.d, self.n_r, self.m_r, self.q = 2, 1, 1, 2
        self.k = 1
        self.n = self.n_r * self.d
        self.m_com = self.m_r * self.d
        self.m_g = self.n * self.k
        self.L0 = 2 * self.m_r * self.m_r  # = 2 (independent of d!)
        self.G_tight = gadget_i64(self.n, self.m_g, self.q)
        rng = np.random.default_rng(seed)
        # Ring elements stored as (..., 2) arrays of coefficients (c0, c1) in Z[X]/(X^2+1)
        self.W0 = rng.integers(0, self.q, size=(self.L0, 2), dtype=np.int64)
        self.R0 = rng.integers(0, self.q, size=(self.L0, 2), dtype=np.int64)
        self.B0 = np.zeros((self.L0 * self.L0, 2), dtype=np.int64)
        for i in range(self.L0):
            for j in range(self.L0):
                p0 = self.W0[i, 0] * self.R0[j, 0] - self.W0[i, 1] * self.R0[j, 1]
                p1 = self.W0[i, 0] * self.R0[j, 1] + self.W0[i, 1] * self.R0[j, 0]
                if i == j:
                    p0 += 1  # G_R = [1]
                self.B0[i * self.L0 + j, 0] = p0 % self.q
                self.B0[i * self.L0 + j, 1] = p1 % self.q
        # Build phi(B0) in Z_q^{2 x 8}
        phi_B = np.zeros((2, self.L0 * self.L0 * 2), dtype=np.int64)
        for idx in range(self.L0 * self.L0):
            c0, c1 = int(self.B0[idx, 0]), int(self.B0[idx, 1])
            phi_B[0, 2 * idx] = c0
            phi_B[1, 2 * idx] = c1
            phi_B[0, 2 * idx + 1] = (-c1) % self.q
            phi_B[1, 2 * idx + 1] = c0
        self.B = phi_B
        self.B_act = self.B
        self.K_rows = self.L0 * self.L0 * self.d
        self.K_act = self.K_rows
        self._Vcache_R = {2: (-self.R0).astype(object)}  # J_2 = I_2 for n_r=m_r=1, q=2
        self._Vmod_cache = {}
        self._Ccache = {}

    @staticmethod
    def _rmul_mat(A, B):
        # A: (r, m, 2), B: (m, c, 2) over Z[X]/(X^2+1), exact object arithmetic
        a0, a1 = A[:, :, 0], A[:, :, 1]
        b0, b1 = B[:, :, 0], B[:, :, 1]
        out = np.empty((A.shape[0], B.shape[1], 2), dtype=object)
        out[:, :, 0] = a0 @ b0 - a1 @ b1
        out[:, :, 1] = a0 @ b1 + a1 @ b0
        return out

    def _Lp(self, N):
        Lp = 2 * self.m_r
        while Lp < N:
            Lp *= 2
        return Lp

    def _get_V_R(self, Lp):
        if Lp not in self._Vcache_R:
            Vh = self._get_V_R(Lp // 2)  # shape (Lp//2, 2)
            # X = I_2 (x) (Vh mod 2) has shape (2, Lp, 2)
            Xh = np.zeros((2, Lp, 2), dtype=object)
            h = Lp // 2
            for j in range(h):
                Xh[0, j, 0] = int(Vh[j, 0]) % self.q
                Xh[0, j, 1] = int(Vh[j, 1]) % self.q
                Xh[1, h + j, 0] = int(Vh[j, 0]) % self.q
                Xh[1, h + j, 1] = int(Vh[j, 1]) % self.q
            V2 = self._Vcache_R[2][None, :, :]  # (1, 2, 2)
            self._Vcache_R[Lp] = self._rmul_mat(V2, Xh)[0]
        return self._Vcache_R[Lp]

    def Verm(self, N):
        N = int(N)
        if N not in self._Vmod_cache:
            Lp = self._Lp(N)
            VR = self._get_V_R(Lp)[:N]  # (N, 2)
            out = np.zeros((2, N), dtype=np.int64)
            for j in range(N):
                out[0, j] = int(VR[j, 0]) % self.q
                out[1, j] = int(VR[j, 1]) % self.q
            self._Vmod_cache[N] = out
        return self._Vmod_cache[N]

    def _base_C_R(self, M_pair):
        # M_pair: (..., 2, 2) -> binary polynomials x0, x1; C = x0*W0[0] + x1*W0[1] mod q
        c0 = (
            M_pair[..., 0, 0] * self.W0[0, 0] - M_pair[..., 0, 1] * self.W0[0, 1]
            + M_pair[..., 1, 0] * self.W0[1, 0] - M_pair[..., 1, 1] * self.W0[1, 1]
        ) % self.q
        c1 = (
            M_pair[..., 0, 0] * self.W0[0, 1] + M_pair[..., 0, 1] * self.W0[0, 0]
            + M_pair[..., 1, 0] * self.W0[1, 1] + M_pair[..., 1, 1] * self.W0[1, 0]
        ) % self.q
        return np.stack([c0, c1], axis=-1)

    def comm_batch(self, Mb):
        B, _, N = Mb.shape
        Lp = self._Lp(N)
        Upad = np.zeros((B, 2, Lp), dtype=np.int64)
        Upad[:, :, :N] = np.mod(Mb, self.q)
        # Pack into ring array (B, Lp, 2)
        cur = Upad.transpose(0, 2, 1)
        while cur.shape[1] > 1:
            cur = self._base_C_R(cur.reshape(B, cur.shape[1] // 2, 2, 2))
        # Convert ring element cur[:, 0, :] -> phi(C) in Z_q^{B x 2 x 2}
        out = np.zeros((B, 2, 2), dtype=np.int64)
        out[:, 0, 0] = cur[:, 0, 0]
        out[:, 1, 0] = cur[:, 0, 1]
        out[:, 0, 1] = (-cur[:, 0, 1]) % self.q
        out[:, 1, 1] = cur[:, 0, 0]
        return out

    def Comm(self, M):
        key = M.tobytes()
        if key not in self._Ccache:
            self._Ccache[key] = self.comm_batch(M[None, :, :])[0]
        return self._Ccache[key]

    def _rec_CZ_R(self, M_R):
        # M_R: (Lp, 2) over {0, 1}
        Lp = M_R.shape[0]
        if Lp == 2:
            C_R = self._base_C_R(M_R)
            # Z_R: (4, 2, 2): block a (a=0,1) has row a*2 + j = x_a * delta_{j, col}
            Z_R = np.zeros((4, 2, 2), dtype=object)
            for a in range(2):
                for col in range(2):
                    Z_R[a * 2 + col, col, 0] = int(M_R[a, 0])
                    Z_R[a * 2 + col, col, 1] = int(M_R[a, 1])
            return C_R, Z_R
        h = Lp // 2
        C0, Z0 = self._rec_CZ_R(M_R[:h])
        C1, Z1 = self._rec_CZ_R(M_R[h:])
        Cp, Zp = self._rec_CZ_R(np.stack([C0, C1], axis=0))
        Vh = self._get_V_R(h)
        Xh = np.zeros((2, Lp, 2), dtype=object)
        for j in range(h):
            Xh[0, j, 0] = int(Vh[j, 0]) % self.q
            Xh[0, j, 1] = int(Vh[j, 1]) % self.q
            Xh[1, h + j, 0] = int(Vh[j, 0]) % self.q
            Xh[1, h + j, 1] = int(Vh[j, 1]) % self.q
        Zmul = self._rmul_mat(Zp, Xh)
        Zmerged = np.concatenate([Z0, Z1], axis=1)
        return Cp, Zmul + Zmerged

    def Open_act(self, M):
        N = M.shape[1]
        Lp = self._Lp(N)
        M_R = np.zeros((Lp, 2), dtype=np.int64)
        M_R[:N, 0] = np.mod(M[0, :], self.q)
        M_R[:N, 1] = np.mod(M[1, :], self.q)
        _, Z_R = self._rec_CZ_R(M_R)
        # Negate & unpack column 0 of each d-block of phi(-Z_R[:, :N]) -> shape (8, N)
        Z_out = np.zeros((8, N), dtype=object)
        for idx in range(4):
            for j in range(N):
                Z_out[2 * idx, j] = -int(Z_R[idx, j, 0])
                Z_out[2 * idx + 1, j] = -int(Z_R[idx, j, 1])
        return Z_out

    def open_act_batch(self, Mb):
        return np.stack([self.Open_act(Mb[i]) for i in range(Mb.shape[0])])

    def expand_Z(self, Z_act):
        return Z_act.copy()

    def B_mx(self, N):
        # Theorem 5.8 exact Module-Decomposed bound: 1 + d * kappa_q * ceil(log2(max(1, N / (2*m_r))))
        kappa = 1 if (self.q & (self.q - 1)) == 0 else self.k
        return 1 + self.d * kappa * ceil_log2_ratio(N, 2 * self.m_r)


def check_module_decomposed_end_to_end():
    from verify_direct_attack import DirectBilinearAttack, trapdoor_norm_bound
    o = ModuleDecomposedCommitD2(seed=22)
    atk = DirectBilinearAttack(o, r_arity=2, bp_mode="bf_carry")
    assert np.count_nonzero(atk.Vmx_2) > 0 and np.count_nonzero(atk.Vmx_N) > 0
    Z_FC, ell_used = atk.recover_full_gadget_trapdoor(strict_diagnostics=True)
    B_obj = o.B.astype(object)
    assert np.array_equal(np.mod(B_obj @ Z_FC, o.q), np.mod(-o.G_tight.astype(object), o.q))
    Szz = build_gadget_kernel_S(o.n, o.m_g, o.q)
    GinvB = Ginv_pad_batch_i64(o.B[None, :, :], o.m_g, o.q)[0].astype(object)
    K_Z = np.hstack([np.eye(o.K_rows, dtype=object) + Z_FC @ GinvB, -(Z_FC @ Szz)])
    rk = matrix(QQ, [[int(x) for x in row] for row in K_Z]).rank()
    assert rk == o.K_rows
    # Unpack a nonzero column into z_R in (Z[X]/(X^2+1))^4 and verify B_R * z_R == 0 (mod 2).
    z_col = next(K_Z[:, j] for j in range(K_Z.shape[1]) if any(int(K_Z[r, j]) != 0 for r in range(o.K_rows)))
    acc0 = acc1 = 0
    for idx in range(4):
        b0, b1 = int(o.B0[idx, 0]), int(o.B0[idx, 1])
        z0, z1 = int(z_col[2 * idx]), int(z_col[2 * idx + 1])
        acc0 += b0 * z0 - b1 * z1
        acc1 += b0 * z1 + b1 * z0
    assert (acc0 % o.q == 0) and (acc1 % o.q == 0)
    zmax = maxabs_np(Z_FC)
    assert zmax <= trapdoor_norm_bound(o, 2)
    n2, s2 = int(np.count_nonzero(atk.Vmx_2)), atk.Vmx_2.size
    nN, sN = int(np.count_nonzero(atk.Vmx_N)), atk.Vmx_N.size
    print(f"[PASS] Module-Decomposed END-TO-END attack (R_q=Z_2[X]/(X^2+1), L0=2 indep. of d)\n"
          f"       Vmx_2 nnz={n2}/{s2} ({100*n2/s2:.0f}%), Vmx_N nnz={nN}/{sN} ({100*nN/sN:.0f}%), "
          f"ell={ell_used}, ||Z_FC||_inf={zmax} ({zmax.bit_length()}b), "
          f"rank_Q(K)={rk}=={o.K_rows}, native B_R*z_R=0")


def check_module_lwe_row0_recovery():
    """Verify Theorem 5.8 Part 2: Search & Decision Module-Decomposed LWE recovery via row 0 of phi."""
    def center_q(arr, q):
        out = np.empty_like(arr, dtype=object)
        half = q // 2
        for idx, val in np.ndenumerate(arr):
            v = int(val) % q
            if v > half:
                v -= q
            out[idx] = v
        return out

    def mul_S_sparse(y_arr, n, k, q):
        is_pow2 = (q & (q - 1)) == 0
        out = np.zeros((1, n * k), dtype=object)
        q_bits = [t for t in range(k) if (q >> t) & 1]
        for i in range(n):
            base = i * k
            for j in range(k - 1):
                out[0, base + j] = 2 * int(y_arr[0, base + j]) - int(y_arr[0, base + j + 1])
            if is_pow2:
                out[0, base + k - 1] = 2 * int(y_arr[0, base + k - 1])
            else:
                out[0, base + k - 1] = sum(int(y_arr[0, base + t]) for t in q_bits)
        return out

    def poly_mul_negacyclic(a, b, d, q):
        out = [0] * d
        for i in range(d):
            for j in range(d):
                if i + j < d:
                    out[i + j] += a[i] * b[j]
                else:
                    out[i + j - d] -= a[i] * b[j]
        return [x % q for x in out]

    def phi_poly(cs, d, q=None):
        M = np.zeros((d, d), dtype=object)
        for c in range(d):
            for r in range(d):
                val = cs[r - c] if c <= r else -cs[r + d - c]
                M[r, c] = (val % q) if q is not None else val
        return M

    def phi_mat(mat_R, d, q=None):
        rr, cc = len(mat_R), len(mat_R[0])
        out = np.zeros((rr * d, cc * d), dtype=object)
        for i in range(rr):
            for j in range(cc):
                out[i * d:(i + 1) * d, j * d:(j + 1) * d] = phi_poly(mat_R[i][j], d, q)
        return out

    rng = np.random.default_rng(5802)
    d, n_r = 4, 2
    for q in [960, 1009, 1024]:
        k = ceil_log(q)
        n_int = n_r * d
        m_g = n_int * k
        # Choose ring column count K_r with K_int = K_r * d >= 3 * m_g
        K_r = (3 * m_g + d - 1) // d
        K_int = K_r * d
        G_t = gadget_i64(n_int, m_g, q).astype(object)
        # Construct ring matrix B_R and short integer gadget trapdoor Z_FC for phi(B_R):
        # Set first n_r*k ring blocks of B_R to G_R = I_{n_r} (x) g^T (so phi(B_R)[:, :m_g] = G_tight after perm)
        B_R = [[[int(x) for x in rng.integers(0, q, size=d)] for _ in range(K_r)] for _ in range(n_r)]
        # Plant G_R in first n_r * k ring columns of B_R -> phi(G_R) has exact block-diagonal I_{n_r} (x) g^T (x) I_d
        for i in range(n_r):
            for j in range(n_r * k):
                B_R[i][j] = [0] * d
            for t in range(k):
                B_R[i][i * k + t] = [(1 << t) % q] + [0] * (d - 1)
        phi_B = phi_mat(B_R, d, q)
        # Build short Z_FC with phi(B_R) * Z_FC == -G_tight (mod q)
        Z_tail = rng.integers(-1, 2, size=(K_int - m_g, m_g), dtype=np.int64).astype(object)
        rem_rhs = np.mod(-(G_t + phi_B[:, m_g:] @ Z_tail), q)
        # Solve phi(G_R) * Z_head == rem_rhs mod q using binary G_tight^{-1} (entries in {0, 1})
        # Column (i*k + t)*d + u of phi(G_R) equals 2^t * e_{i*d + u}
        Z_head = np.zeros((m_g, m_g), dtype=object)
        for i in range(n_r):
            for u in range(d):
                row_int = i * d + u
                for col in range(m_g):
                    val = int(rem_rhs[row_int, col])
                    for t in range(k):
                        Z_head[(i * k + t) * d + u, col] = (val >> t) & 1
        Z_FC = np.vstack([Z_head, Z_tail])
        assert np.array_equal(np.mod(phi_B @ Z_FC, q), np.mod(-G_t, q))
        # Sample native Module-LWE instance v_R^T = s_R^T B_R + e_R^T mod q over R_q
        s_R = [[int(x) for x in rng.integers(0, q, size=d)] for _ in range(n_r)]
        e_R = [[int(x) for x in rng.integers(-1, 2, size=d)] for _ in range(K_r)]
        v_R = []
        for j in range(K_r):
            acc = list(e_R[j])
            for i in range(n_r):
                pr = poly_mul_negacyclic(s_R[i], B_R[i][j], d, q)
                acc = [(acc[u] + pr[u]) % q for u in range(d)]
            v_R.append(acc)
        # Row 0 of phi(v_R^T) is a standard integer LWE sample over phi(B_R) with identical ||e||_inf
        v_row0 = phi_mat([v_R], d, q)[0:1, :]
        e_row0 = phi_mat([e_R], d, None)[0:1, :]
        assert maxabs_np(-(e_row0 @ Z_FC)) < q / (2.0 * (k + 1))

        def recover_and_decide(vr_cand):
            vr0 = phi_mat([vr_cand], d, q)[0:1, :]
            y = np.mod(-(vr0 @ Z_FC), q)
            w = center_q(mul_S_sparse(y, n_int, k, q), q)
            s0_list = []
            for idx in range(n_int):
                wb = [int(w[0, idx * k + j]) for j in range(k)]
                num = wb[k - 1] + sum((q >> (j + 1)) * wb[j] for j in range(k - 1))
                if num % q != 0:
                    return False, None
                s0_list.append((int(y[0, idx * k]) - (num // q)) % q)
            s0_arr = np.array([s0_list], dtype=object)
            if maxabs_np(center_q(vr0 - s0_arr @ phi_B, q)) > 1:
                return False, None
            s_rec = []
            for i in range(n_r):
                blk = [int(s0_list[i * d + c]) % q for c in range(d)]
                s_rec.append([blk[0]] + [(-blk[d - u]) % q for u in range(1, d)])
            return True, s_rec

        ok, s_rec = recover_and_decide(v_R)
        assert ok and s_rec == s_R
        fp = sum(
            1 for _ in range(200)
            if recover_and_decide([[int(x) for x in rng.integers(0, q, size=d)] for _ in range(K_r)])[0]
        )
        assert fp == 0, f"Unexpected Module-LWE false positive at q={q}: {fp}"
    print("[PASS] Module-Decomposed LWE (Thm 5.8 Pt 2): row-0 phi Search & Decision recovery (d=4, q in {960,1009,1024}, 0/200 FP)")


if __name__ == "__main__":
    print("========================================================================")
    print("CHECK D: Delta=1 Base-b Compression, Narrow-W Succinct, Module-Decomp.")
    print("========================================================================")
    check_delta1_base_b_decomposed(1, 4, 9, r=2, Delta=1, N=19, seed=1)
    check_delta1_base_b_decomposed(1, 4, 15, r=2, Delta=1, N=19, seed=2)
    check_delta1_base_b_decomposed(1, 4, 16, r=2, Delta=1, N=80, seed=3)
    check_delta1_base_b_decomposed(1, 5, 17, r=2, Delta=1, N=120, seed=4)
    # Regression: q=32 is a power of two but b=6 is NOT dyadic.
    # kappa_q,b=2, so reusing kappa_q=1 would falsely assert row sparsity one.
    check_delta1_base_b_decomposed(1, 5, 32, r=2, Delta=1, N=80, seed=5)
    # The initial N < m_com branch requires explicit output padding.
    check_delta1_base_b_decomposed(1, 4, 8, r=2, Delta=1, N=3, seed=6)
    check_narrow_succinct(1, 3, 7, k_W=1, r=2, seed=7)
    check_narrow_succinct(2, 6, 7, k_W=1, r=2, seed=8)
    check_narrow_succinct(1, 5, 31, k_W=1, r=2, seed=9)
    check_narrow_succinct(1, 4, 6, k_W=1, r=2, seed=10)
    check_narrow_succinct(1, 4, 15, k_W=1, r=2, seed=12)
    check_module_decomposed_phi(d=4, n_r=1, m_r=2, q=3, mult=1, seed=11)
    check_module_decomposed_phi(d=8, n_r=1, m_r=2, q=4, mult=2, seed=11)
    check_module_decomposed_phi(d=8, n_r=1, m_r=2, q=3, mult=4, seed=13)
    check_module_decomposed_end_to_end()
    check_module_lwe_row0_recovery()
