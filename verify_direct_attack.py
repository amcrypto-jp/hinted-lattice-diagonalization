"""
Full end-to-end over-Z verification of Direct Column-Wise Bilinear Diagonalization
(native commitment width m_com, tight gadget width m_g = n*ceil(log2 q), leaf lb^(1)=2,
single-row sparsity of U_{i,j,t}*Vmx, Theorem 3.7 Barrington-Free Carry-Propagating BPs,
and both binary r=2 and optimal ternary r=3 merge arities) across:
  1. Square-block Decomposed SIS/LWE (L=2m^2: q=2, q=3 prime, q=4 composite, UNIFORM R;
     Gaussian R; printed threshold L=8m^2=32; and optimal ternary arity r=3);
  2. AMR Rectangular DSample + ExtDSIS (t=2*m_AMR*n_AMR: q=2, q=3 prime, q=5 prime, and ternary r=3);
  3. Uniform-B 2m^2-Succinct SIS/LWE via Wee 2025a Lemma 5 (q=2, q=3 prime, and q=4 composite, genuine short T);
  4. Uncached direct-M' variant (Remark 3.9) verifying the tighter Lambda_r^{dir} bound.

Every run enforces:
  - no mod-q clamping on openings Z or kernels K (exact Python arbitrary-precision ints),
  - full rational row rank of K over Q, universal master-key cancellation, and
    the exact norm bound from Theorem 3.8 (Eq. (15)).
  - Nonzero Vmx/C_D/C_F and nonzero self-referential cancellation are reported as
    optional diagnostics (NOT theorem hypotheses), with strict diagnostics available
    for the designated nondegenerate constructions.
Degenerate W/R cases explicitly allow any of these diagnostics to vanish while
continuing to enforce the actual theorem outputs. Independent R/T_bot Gaussian
components use discrete integer Gaussian sampling; conditional coset completions
remain deterministic SNF/LLL constructions rather than a distribution-matched
coset-Gaussian trapdoor simulator.
"""
import itertools
import math
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from core_lattice import (
    ceil_log, ceil_log2_ratio, gadget_i64, Ginv_pad_batch_i64, bits_unpadded_np,
    build_gadget_kernel_S, maxabs_np,
    DecomposedCommit, AMRRectangularCommit, SuccinctWeeLemma5
)


class DirectBilinearAttack:
    """
    Exact over-Z r-ary Direct Column-Wise Bilinear Diagonalization (Theorems 3.6 & 3.7):
      - Supports arbitrary merge arity r_arity >= 2 (binary r=2 and optimal ternary r=3)
      - Native commitment width m_com (zero 4m padding) & tight gadget width m_g = n*ceil(log2 q)
      - Sparse multi-index cross-tensoring (skipping structural Kronecker zero blocks)
      - Asserts single-row sparsity (<= k nonzero rows) of G_tight^{-1}(U_{i,j,t} Vmx)
      - Uses Theorem 3.7 zero-dummy-layer Barrington-Free Carry-Propagating Layered BPs
        (bp_mode="bf_carry") or compact mod-q state BPs (bp_mode="mod_acc")
    """

    def __init__(self, o, r_arity=2, bp_mode="bf_carry"):
        self.o = o
        self.r = int(r_arity)
        assert self.r >= 2
        self.bp_mode = bp_mode
        self.n, self.q, self.k = o.n, o.q, o.k
        self.m_com, self.m_g = o.m_com, o.m_g
        self.G = o.G_tight
        self.K_rows, self.K_act = o.K_rows, o.K_act
        self.B_act = np.array([[int(x) for x in row] for row in o.B_act], dtype=object)

        self.lb = self.m_com * self.m_g * self.k + 1
        self.lb1 = 2

        Mbin = np.zeros((self.m_com, self.m_g * self.lb), dtype=np.int64)
        pos = 0
        for c in range(self.m_g):
            for u in range(self.m_com):
                for t in range(self.k):
                    Mbin[u, pos * self.m_g + c] = (1 << t) % self.q
                    pos += 1
        self.Mbin = Mbin

        self.Mbin1 = np.zeros((2 * self.m_g, 2 * self.m_g), dtype=np.int64)
        self.Mbin1[:self.m_g, self.m_g:] = np.eye(self.m_g, dtype=np.int64)
        self.Mbin1[self.m_g:, :self.m_g] = np.eye(self.m_g, dtype=np.int64)

        self.Ns2 = self.m_g * (self.lb1 ** self.r)
        self.Ns = self.m_g * (self.lb ** self.r)
        self.Vmx_2 = o.Verm(self.Ns2)[:self.m_com, :].copy()
        self.Vmx_N = o.Verm(self.Ns)[:self.m_com, :].copy()

        self.D2 = np.hstack([np.zeros((self.n, self.Ns2 - self.m_g), dtype=np.int64), self.G])
        self.CD2 = o.Comm(self.D2)[:, :self.m_com].copy()
        self.ZD2_act = o.Open_act(self.D2)

        self.D = np.hstack([np.zeros((self.n, self.Ns - self.m_g), dtype=np.int64), self.G])
        self.CD = o.Comm(self.D)[:, :self.m_com].copy()
        self.ZD_act = o.Open_act(self.D)

        self.Bnum = self.n * self.m_com * self.k
        self.Us = []
        for i in range(self.n):
            for j in range(self.m_com):
                for t in range(self.k):
                    U = np.zeros((self.n, self.m_com), dtype=np.int64)
                    U[i, j] = (1 << t) % self.q
                    self.Us.append(U)

        self.Vcache = {}
        self.Hlev = {}
        self.Clev = {}
        self.C_block_cache = {}
        self.ZLcache = {}
        self.CM_basis_cache = {}
        self.ZC_batch_cache = {}
        self.ZM_basis_cache = {}
        self.baseC22_cache = {}
        self.baseZ22_cache = {}

        self.BPcache = {}

    def lb_of(self, ell):
        return self.lb1 if ell == 1 else self.lb

    def b_of(self, ell, xbits):
        if ell == 1:
            return [int(xbits[0]) & 1, 1]
        return bits_unpadded_np(self.V(xbits), self.q).tolist() + [1]

    def Wx_np(self, b_children):
        w_vec = np.array([1], dtype=np.int64)
        for bc in b_children:
            w_vec = np.kron(w_vec, np.array(bc, dtype=np.int64))
        return np.kron(w_vec[:, None], np.eye(self.m_g, dtype=np.int64))

    def V(self, xbits):
        key = tuple(int(x) for x in xbits)
        if key in self.Vcache:
            return self.Vcache[key]
        ell = len(key)
        if ell == 1:
            V = np.zeros((2 * self.m_g, self.m_g), dtype=np.int64)
            V[:self.m_g, :] = np.eye(self.m_g, dtype=np.int64)
            V[self.m_g:, :] = int(key[0]) * np.eye(self.m_g, dtype=np.int64)
        else:
            h = ell // self.r
            b_ch = [self.b_of(h, key[c * h:(c + 1) * h]) for c in range(self.r)]
            Wx = self.Wx_np(b_ch)
            Vmx = self.Vmx_2 if ell == self.r else self.Vmx_N
            V = np.mod(Vmx @ Wx, self.q)
        self.Vcache[key] = V
        return V

    def y_of(self, ell, xbits):
        h = ell // self.r
        out = []
        for c in range(self.r):
            xc = xbits[c * h:(c + 1) * h]
            out.extend(list(xc))
            out.extend(self.b_of(h, xc))
        return out

    def _init_static(self, ell):
        if ell in self.Hlev:
            return
        n, m_g, q = self.n, self.m_g, self.q
        if ell == 1:
            lb_c = self.lb1
            lu = 1 + lb_c
            Ms = []
            for xb in [0, 1]:
                bb = [xb, 1]
                ub = [xb] + bb
                M_b = np.zeros((n * lu * lb_c, m_g), dtype=np.int64)
                for i in range(lu):
                    for kk in range(lb_c):
                        if ub[i] and bb[kk]:
                            r0 = (i * lb_c + kk) * n
                            M_b[r0:r0 + n, :] = self.G
                Ms.append(M_b)
            self.Clev[1] = np.hstack([Ms[0], np.mod(Ms[1] - Ms[0], q)])
            self.Hlev[1] = {"lu": lu, "lb": lb_c}
            return
        h = ell // self.r
        self._init_static(h)
        self.get_C(h)
        C_child = self.Clev[h]
        lb_ch = self.lb_of(h)
        tu = h + lb_ch
        lu = ell + self.lb
        Mbin_ch = self.Mbin1 if h == 1 else self.Mbin
        CMbin = np.mod(C_child @ Mbin_ch, q)
        # Shape (tu, lb_ch, n, lb_ch, m_g): [t_local, a_c, row_n, a'_c, col_mg]
        CM_blk = np.ascontiguousarray(CMbin.reshape(tu, lb_ch, n, lb_ch, m_g))
        self.Hlev[ell] = {"tu": tu, "lu": lu, "lb_ch": lb_ch, "CM_blk": CM_blk}

    def get_CM_basis(self, ell, u):
        key = (int(ell), int(u))
        if key not in self.CM_basis_cache:
            self._init_static(ell)
            n, m_g, q, r = self.n, self.m_g, self.q, self.r
            H = self.Hlev[ell]
            tu, lb_ch, CM_blk = H["tu"], H["lb_ch"], H["CM_blk"]
            M_cur = lb_ch ** r
            N = self.Ns2 if ell == r else self.Ns
            Vmx = self.Vmx_2 if ell == r else self.Vmx_N
            Mt = np.mod(self.Us[u] @ Vmx, q)
            Ginv_all = Ginv_pad_batch_i64(Mt[None, :, :], m_g, q)[0]
            # Verify Lemma 3.5 Step 2 single-row sparsity: <= k nonzero rows.
            assert int(np.sum(np.any(Ginv_all != 0, axis=1))) <= self.k
            # G_grid shape: (lb_ch, ..., lb_ch, m_g, m_g) with r leading axes of size lb_ch
            G_grid = Ginv_all.reshape(m_g, M_cur, m_g).transpose(1, 0, 2).reshape(*(lb_ch,) * r, m_g, m_g)

            Cp_batch = np.zeros((r * tu, n, N), dtype=np.int64)
            # For each child c in [r], contract a_c against axis c of G_grid:
            #   (C'_{U,c,t})_{:, a'} = sum_{a_c} CM_blk[t, a_c, :, a'_c, :] @ G_grid[a'[c <- a_c]]
            for c in range(r):
                # Move axis c of G_grid to position 0 -> shape (lb_ch, lb_ch^{r-1}, m_g, m_g)
                axes_perm = [c] + [d for d in range(r) if d != c] + [r, r + 1]
                G_c = np.ascontiguousarray(G_grid.transpose(*axes_perm).reshape(lb_ch, lb_ch ** (r - 1), m_g, m_g))
                # CM_blk has shape (tu, lb_ch[a_c], n, lb_ch[a'_c], m_g[k1])
                # Contract k1 and sum over a_c using tensordot over (a_c, k1) = axes (1, 4) vs (0, 2):
                # Result shape: (tu, n, lb_ch[a'_c], lb_ch^{r-1}[other], m_g[k2])
                prod_c = np.mod(np.tensordot(CM_blk, G_c, axes=([1, 4], [0, 2])), q)
                # Move a'_c back into slot c among the r tuple axes.
                # Current axes of prod_c: 0=tu, 1=n, 2=a'_c, 3..r+1 = other r-1 axes, r+2 = m_g
                prod_unflat = prod_c.reshape(tu, n, lb_ch, *(lb_ch,) * (r - 1), m_g)
                inv_axes = [0, 1]
                other_pos = 3
                for d in range(r):
                    if d == c:
                        inv_axes.append(2)
                    else:
                        inv_axes.append(other_pos)
                        other_pos += 1
                inv_axes.append(r + 2)
                Cp_c = prod_unflat.transpose(*inv_axes).reshape(tu, n, N)
                Cp_batch[c * tu:(c + 1) * tu] = Cp_c

            C_batch = self.o.comm_batch(Cp_batch)[:, :, :self.m_com]
            self.CM_basis_cache[key] = ([C_batch[i] for i in range(r * tu)], Cp_batch)
        return self.CM_basis_cache[key]

    def get_ZM_basis(self, ell, u, xbits):
        key = (int(ell), int(u), tuple(int(b) for b in xbits))
        if key not in self.ZM_basis_cache:
            _, Cp_batch = self.get_CM_basis(ell, u)
            H = self.Hlev[ell]
            tu, lb_ch = H["tu"], H["lb_ch"]
            r, m_g, q, K_act = self.r, self.m_g, self.q, self.K_act
            h = ell // r
            x_ch = [xbits[c * h:(c + 1) * h] for c in range(r)]
            b_ch = [self.b_of(h, x_ch[c]) for c in range(r)]
            Z_ch = [self.Z_L_act(h, x_ch[c]) for c in range(r)]

            Zp = np.zeros((r * tu, K_act, m_g), dtype=object)
            if any(np.any(Zc) for Zc in Z_ch):
                M_cur = lb_ch ** r
                Vmx = self.Vmx_2 if ell == r else self.Vmx_N
                Mt = np.mod(self.Us[u] @ Vmx, q)
                Ginv_all = Ginv_pad_batch_i64(Mt[None, :, :], m_g, q)[0]
                Gnp = Ginv_all.reshape(m_g, M_cur, m_g).transpose(1, 0, 2).astype(object)
                # Precompute for each c and a_c: sum_{a_{-c}: prod_{d!=c} b^{(d)}_{a_d} == 1} Gnp[a]
                for c in range(r):
                    Zc = Z_ch[c]
                    if not np.any(Zc):
                        continue
                    G_sum_ac = [np.zeros((m_g, m_g), dtype=object) for _ in range(lb_ch)]
                    for a_tup in itertools.product(range(lb_ch), repeat=r):
                        pr_other = 1
                        flat = 0
                        for d_i in range(r):
                            flat = flat * lb_ch + a_tup[d_i]
                            if d_i != c:
                                pr_other &= b_ch[d_i][a_tup[d_i]]
                        if pr_other:
                            G_sum_ac[a_tup[c]] = G_sum_ac[a_tup[c]] + Gnp[flat]
                    for t_loc in range(tu):
                        acc = np.zeros((K_act, m_g), dtype=object)
                        for ac in range(lb_ch):
                            if np.any(G_sum_ac[ac]):
                                s_blk = t_loc * lb_ch + ac
                                Zblk = Zc[s_blk * K_act:(s_blk + 1) * K_act, :]
                                if np.any(Zblk):
                                    acc = acc + (Zblk @ G_sum_ac[ac])
                        Zp[c * tu + t_loc] = acc

            Wx = self.Wx_np(b_ch).astype(object)
            if Cp_batch.shape[2] <= 64:
                zc_key = (int(ell), int(u))
                if zc_key not in self.ZC_batch_cache:
                    self.ZC_batch_cache[zc_key] = self.o.open_act_batch(Cp_batch)
                ZC_batch = self.ZC_batch_cache[zc_key]
                Ztot = [Zp[i] + (ZC_batch[i] @ Wx) for i in range(r * tu)]
            else:
                # Stream one matrix at a time for large N_cur to keep RAM tiny (< 500 MB RSS)
                Ztot = [Zp[i] + (self.o.Open_act(Cp_batch[i]) @ Wx) for i in range(r * tu)]
            self.ZM_basis_cache[key] = Ztot
        return self.ZM_basis_cache[key]

    def _build_bf_carry_bp(self, ell, j_out):
        """Theorem 3.7 zero-dummy-layer Barrington-Free Carry-Propagating Layered BP."""
        H = self.Hlev[ell]
        tu, lb_ch = H["tu"], H["lb_ch"]
        r_arity, lb, k, q, m_g, m_com = self.r, self.lb, self.k, self.q, self.m_g, self.m_com
        ell_ch = ell // r_arity
        i_u = j_out // lb
        kb = j_out % lb
        is_pow2 = (q & (q - 1)) == 0
        M = lb_ch ** r_arity
        Vmx = self.Vmx_2 if ell == r_arity else self.Vmx_N

        raw_reads = []
        pending_pre = [lambda st: st]

        def apply_det(fn):
            if raw_reads:
                pv, pfn = raw_reads[-1]
                raw_reads[-1] = [pv, lambda st, b, f0=pfn, f1=fn: f1(f0(st, b))]
            else:
                f0 = pending_pre[0]
                pending_pre[0] = lambda st, f0_=f0, f1=fn: f1(f0_(st))

        def add_read(v_idx, step_fn):
            if pending_pre[0] is not None:
                pre = pending_pre[0]
                pending_pre[0] = None
                raw_reads.append([v_idx, lambda st, b, pr=pre, sf=step_fn: sf(pr(st), b)])
            else:
                raw_reads.append([v_idx, step_fn])

        def get_v_arr(r_bit):
            entry_idx = r_bit // k
            col, row = entry_idx // m_com, entry_idx % m_com
            v_arr = np.zeros((lb_ch,) * r_arity, dtype=np.int64)
            for a_tup in itertools.product(range(lb_ch), repeat=r_arity):
                flat = 0
                for d_i in range(r_arity):
                    flat = flat * lb_ch + a_tup[d_i]
                v_arr[a_tup] = int(Vmx[row, flat * m_g + col]) % q
            return v_arr

        def emit_pow2(r_bit, guard_dead):
            bitpos = r_bit % k
            v_arr = get_v_arr(r_bit)
            apply_det(lambda st: ("dead",) if (st[0] == "dead" or (guard_dead and st[4] == 0)) else ("p2", 0, (0,) * (r_arity - 1), st[3], st[4]))
            for t_bit in range(bitpos + 1):
                def rec(d, pref_idx):
                    yb = d * tu + ell_ch
                    if d < r_arity - 1:
                        for ad in range(lb_ch):
                            if not np.any((v_arr[pref_idx + (ad,)] >> t_bit) & 1):
                                continue
                            def sm(st, b, d_=d):
                                if st[0] == "dead":
                                    return st
                                _, c, pf, ou, ob = st
                                pp = 1 if d_ == 0 else pf[d_ - 1]
                                return ("p2", c, pf[:d_] + (pp & b,) + (0,) * (r_arity - 2 - d_), ou, ob)
                            add_read(yb + ad, sm)
                            rec(d + 1, pref_idx + (ad,))
                    else:
                        for ad in range(lb_ch):
                            if not ((int(v_arr[pref_idx + (ad,)]) >> t_bit) & 1):
                                continue
                            def sl(st, b):
                                if st[0] == "dead":
                                    return st
                                _, c, pf, ou, ob = st
                                return ("p2", c + (pf[r_arity - 2] & b), pf, ou, ob)
                            add_read(yb + ad, sl)
                rec(0, ())
                if t_bit < bitpos:
                    apply_det(lambda st: st if st[0] == "dead" else ("p2", st[1] >> 1, (0,) * (r_arity - 1), st[3], st[4]))

            def fin(st):
                if st[0] == "dead":
                    return ("dead",)
                bv = st[1] & 1
                return ("idle", 0, 0, bv, st[4]) if guard_dead else (("dead",) if bv == 0 else ("idle", 0, 0, st[3], 1))
            apply_det(fin)

        def emit_gen(r_bit, guard_dead):
            bitpos = r_bit % k
            v_arr = get_v_arr(r_bit)
            s_shift = max(0, (k - 1) - math.ceil(math.log2(M + 1)))
            kp = math.ceil(math.log2((M + 1) * q))
            apply_det(lambda st: ("dead",) if (st[0] == "dead" or (guard_dead and st[4] == 0)) else ("g1", 0, (0,) * (r_arity - 1), st[3], st[4]))

            def rec1(d, pref_idx):
                yb = d * tu + ell_ch
                if d < r_arity - 1:
                    for ad in range(lb_ch):
                        if not np.any(v_arr[pref_idx + (ad,)] >> s_shift):
                            continue
                        def sm1(st, b, d_=d):
                            if st[0] == "dead":
                                return st
                            _, stl, pf, ou, ob = st
                            pp = 1 if d_ == 0 else pf[d_ - 1]
                            return ("g1", stl, pf[:d_] + (pp & b,) + (0,) * (r_arity - 2 - d_), ou, ob)
                        add_read(yb + ad, sm1)
                        rec1(d + 1, pref_idx + (ad,))
                else:
                    for ad in range(lb_ch):
                        vt = int(v_arr[pref_idx + (ad,)]) >> s_shift
                        if vt == 0:
                            continue
                        def sl1(st, b, vt_=vt):
                            if st[0] == "dead":
                                return st
                            _, stl, pf, ou, ob = st
                            return ("g1", stl + (pf[r_arity - 2] & b) * vt_, pf, ou, ob)
                        add_read(yb + ad, sl1)
            rec1(0, ())

            apply_det(lambda st: st if st[0] == "dead" else ("g2", ((st[1] << s_shift) // q), 0, 0, (0,) * (r_arity - 1), 0, 0, st[3], st[4]))
            for t_bit in range(kp):
                def rec2(d, pref_idx):
                    yb = d * tu + ell_ch
                    if d < r_arity - 1:
                        for ad in range(lb_ch):
                            if not np.any((v_arr[pref_idx + (ad,)] >> t_bit) & 1):
                                continue
                            def sm2(st, b, d_=d):
                                if st[0] == "dead":
                                    return st
                                _, qh, c0, dlt, pf, o0, o1, ou, ob = st
                                assert 0 <= c0 <= 2 * M - 1 and abs(dlt) <= 1
                                pp = 1 if d_ == 0 else pf[d_ - 1]
                                return ("g2", qh, c0, dlt, pf[:d_] + (pp & b,) + (0,) * (r_arity - 2 - d_), o0, o1, ou, ob)
                            add_read(yb + ad, sm2)
                            rec2(d + 1, pref_idx + (ad,))
                    else:
                        for ad in range(lb_ch):
                            if not ((int(v_arr[pref_idx + (ad,)]) >> t_bit) & 1):
                                continue
                            def sl2(st, b):
                                if st[0] == "dead":
                                    return st
                                _, qh, c0, dlt, pf, o0, o1, ou, ob = st
                                nc0 = c0 + (pf[r_arity - 2] & b)
                                assert 0 <= nc0 <= 2 * M and abs(dlt) <= 1
                                return ("g2", qh, nc0, dlt, pf, o0, o1, ou, ob)
                            add_read(yb + ad, sl2)
                rec2(0, ())

                # Delayed-constant end-of-layer map: add bit_t(A_0), bit_t(A_1) right before
                # recording (o_0, o_1) and right-shifting so stored states keep c0 <= 2M-1 and |delta| <= 1.
                def end_l(st, tt=t_bit):
                    if st[0] == "dead":
                        return st
                    _, qh, c0, dlt, pf, o0, o1, ou, ob = st
                    c1 = c0 + dlt
                    a0, a1 = (1 << kp) - qh * q, (1 << kp) - (qh + 1) * q
                    c0 = c0 + ((a0 >> tt) & 1)
                    c1 = c1 + ((a1 >> tt) & 1)
                    assert 0 <= c0 <= 2 * M + 1
                    if tt == bitpos:
                        o0, o1 = c0 & 1, c1 & 1
                    nc0, nc1 = c0 >> 1, c1 >> 1
                    assert 0 <= nc0 <= M and abs(nc1 - nc0) <= 1
                    return ("g2", qh, nc0, nc1 - nc0, (0,) * (r_arity - 1), o0, o1, ou, ob)
                apply_det(end_l)

            def fin_g(st):
                if st[0] == "dead":
                    return ("dead",)
                _, qh, c0, dlt, _, o0, o1, ou, ob = st
                c1 = c0 + dlt
                assert c1 in (0, 1)
                bv = o1 if c1 == 1 else o0
                return ("idle", 0, 0, bv, ob) if guard_dead else (("dead",) if bv == 0 else ("idle", 0, 0, ou, 1))
            apply_det(fin_g)

        if kb == lb - 1:
            apply_det(lambda st: ("idle", 0, 0, st[3], 1))
        else:
            if is_pow2:
                emit_pow2(kb, guard_dead=False)
            else:
                emit_gen(kb, guard_dead=False)

        if i_u < ell:
            child_c = i_u // ell_ch
            offset_c = i_u % ell_ch
            idx_x = child_c * tu + offset_c
            def read_x(st, b):
                if st[0] == "dead" or st[4] == 0:
                    return ("dead",)
                return ("idle", 0, 0, b, 1)
            add_read(idx_x, read_x)
        else:
            r_bit_u = i_u - ell
            if r_bit_u == lb - 1:
                apply_det(lambda st: ("dead",) if (st[0] == "dead" or st[4] == 0) else ("idle", 0, 0, 1, 1))
            else:
                if is_pow2:
                    emit_pow2(r_bit_u, guard_dead=True)
                else:
                    emit_gen(r_bit_u, guard_dead=True)

        if not raw_reads:
            pre = pending_pre[0]
            raw_reads.append([0, lambda st, b, pr=pre: pr(st)])

        layers = [[("idle", 0, 0, 0, 0)]]
        for (_, fn) in raw_reads:
            nxt, seen = [], {}
            for st in layers[-1]:
                for b in (0, 1):
                    ns = fn(st, b)
                    if ns not in seen:
                        seen[ns] = len(nxt)
                        nxt.append(ns)
            layers.append(nxt)
        T = len(raw_reads)
        W = max(1, max(len(L) for L in layers))
        sigma_r = sum(lb_ch ** d for d in range(1, r_arity + 1))
        T_thm = (2 * k * sigma_r) if is_pow2 else (2 * (k + 1) * sigma_r)
        W_thm = ((2 ** r_arity) * M) if is_pow2 else (13 * (2 ** r_arity) * (M ** 2))
        assert T <= T_thm, f"BF-BP length T={T} exceeded Theorem 3.7 bound {T_thm}"
        assert W <= W_thm, f"BF-BP width W={W} exceeded Theorem 3.7 bound {W_thm}"
        i_list = [st[0] for st in raw_reads]
        tr0, tr1 = [], []
        for t in range(T):
            prev, nxt = layers[t], layers[t + 1]
            nidx = {st: i for i, st in enumerate(nxt)}
            fn = raw_reads[t][1]
            tr0.append(np.array([nidx[fn(st, 0)] for st in prev], dtype=np.int64))
            tr1.append(np.array([nidx[fn(st, 1)] for st in prev], dtype=np.int64))
        labels = np.array(
            [1 if (st[0] == "idle" and st[3] == 1 and st[4] == 1) else 0 for st in layers[-1]],
            dtype=np.int64,
        )
        return (T, W, i_list, tr0, tr1, labels)

    def _build_mod_acc_bp(self, ell, j_out):
        """Compact state-minimized reference BP for fast multi-level large-M verification."""
        H = self.Hlev[ell]
        tu, lb_ch = H["tu"], H["lb_ch"]
        r_arity, lb, k, q, m_g, m_com = self.r, self.lb, self.k, self.q, self.m_g, self.m_com
        ell_ch = ell // r_arity
        i_u = j_out // lb
        kb = j_out % lb
        Vmx = self.Vmx_2 if ell == r_arity else self.Vmx_N

        raw_reads = []
        pending_pre = [lambda st: st]

        def apply_det(fn):
            if raw_reads:
                pv, pfn = raw_reads[-1]
                raw_reads[-1] = [pv, lambda st, b, f0=pfn, f1=fn: f1(f0(st, b))]
            else:
                f0 = pending_pre[0]
                pending_pre[0] = lambda st, f0_=f0, f1=fn: f1(f0_(st))

        def add_read(v_idx, step_fn):
            if pending_pre[0] is not None:
                pre = pending_pre[0]
                pending_pre[0] = None
                raw_reads.append([v_idx, lambda st, b, pr=pre, sf=step_fn: sf(pr(st), b)])
            else:
                raw_reads.append([v_idx, step_fn])

        def emit_mod_q(r_bit, guard_dead):
            bitpos = r_bit % k
            entry_idx = r_bit // k
            col, row = entry_idx // m_com, entry_idx % m_com
            v_arr = np.zeros((lb_ch,) * r_arity, dtype=np.int64)
            for a_tup in itertools.product(range(lb_ch), repeat=r_arity):
                flat = 0
                for d_i in range(r_arity):
                    flat = flat * lb_ch + a_tup[d_i]
                v_arr[a_tup] = int(Vmx[row, flat * m_g + col]) % q
            apply_det(lambda st: ("dead",) if (st[0] == "dead" or (guard_dead and st[4] == 0)) else ("acc", 0, (0,) * (r_arity - 1), st[3], st[4]))

            def rec(d, pref_idx):
                yb = d * tu + ell_ch
                if d < r_arity - 1:
                    for ad in range(lb_ch):
                        if not np.any(v_arr[pref_idx + (ad,)]):
                            continue
                        def sm(st, b, d_=d):
                            if st[0] == "dead":
                                return st
                            _, acc, pf, ou, ob = st
                            pp = 1 if d_ == 0 else pf[d_ - 1]
                            return ("acc", acc, pf[:d_] + (pp & b,) + (0,) * (r_arity - 2 - d_), ou, ob)
                        add_read(yb + ad, sm)
                        rec(d + 1, pref_idx + (ad,))
                else:
                    for ad in range(lb_ch):
                        cf = int(v_arr[pref_idx + (ad,)])
                        if cf == 0:
                            continue
                        def sl(st, b, cf_=cf):
                            if st[0] == "dead":
                                return st
                            _, acc, pf, ou, ob = st
                            return ("acc", (acc + (pf[r_arity - 2] & b) * cf_) % q, pf, ou, ob)
                        add_read(yb + ad, sl)
            rec(0, ())

            def fin(st):
                if st[0] == "dead":
                    return ("dead",)
                bv = (st[1] >> bitpos) & 1
                return ("idle", 0, 0, bv, st[4]) if guard_dead else (("dead",) if bv == 0 else ("idle", 0, 0, st[3], 1))
            apply_det(fin)

        if kb == lb - 1:
            apply_det(lambda st: ("idle", 0, 0, st[3], 1))
        else:
            emit_mod_q(kb, guard_dead=False)

        if i_u < ell:
            child_c = i_u // ell_ch
            offset_c = i_u % ell_ch
            idx_x = child_c * tu + offset_c
            add_read(idx_x, lambda st, b: ("dead",) if (st[0] == "dead" or st[4] == 0) else ("idle", 0, 0, b, 1))
        else:
            r_bit_u = i_u - ell
            if r_bit_u == lb - 1:
                apply_det(lambda st: ("dead",) if (st[0] == "dead" or st[4] == 0) else ("idle", 0, 0, 1, 1))
            else:
                emit_mod_q(r_bit_u, guard_dead=True)

        if not raw_reads:
            pre = pending_pre[0]
            raw_reads.append([0, lambda st, b, pr=pre: pr(st)])

        layers = [[("idle", 0, 0, 0, 0)]]
        for (_, fn) in raw_reads:
            nxt, seen = [], {}
            for st in layers[-1]:
                for b in (0, 1):
                    ns = fn(st, b)
                    if ns not in seen:
                        seen[ns] = len(nxt)
                        nxt.append(ns)
            layers.append(nxt)
        T = len(raw_reads)
        W = max(1, max(len(L) for L in layers))
        i_list = [st[0] for st in raw_reads]
        tr0, tr1 = [], []
        for t in range(T):
            prev, nxt = layers[t], layers[t + 1]
            nidx = {st: i for i, st in enumerate(nxt)}
            fn = raw_reads[t][1]
            tr0.append(np.array([nidx[fn(st, 0)] for st in prev], dtype=np.int64))
            tr1.append(np.array([nidx[fn(st, 1)] for st in prev], dtype=np.int64))
        labels = np.array(
            [1 if (st[0] == "idle" and st[3] == 1 and st[4] == 1) else 0 for st in layers[-1]],
            dtype=np.int64,
        )
        return (T, W, i_list, tr0, tr1, labels)

    def get_BP_fj(self, ell, j_out):
        key = (int(ell), int(j_out))
        if key in self.BPcache:
            return self.BPcache[key]
        res = self._build_bf_carry_bp(ell, j_out) if self.bp_mode == "bf_carry" else self._build_mod_acc_bp(ell, j_out)
        # Reuse the same layered transition table across C-evaluation and
        # active-path opening accumulation. Very large BPs remain streamed by
        # caller control, but rebuilding every medium-width table wastes time and
        # can also create more temporary allocation than retaining the table.
        if res[1] <= 100000:
            self.BPcache[key] = res
        return res

    def get_baseC22_arr(self, ell):
        if ell not in self.baseC22_cache:
            by_u = [self.get_CM_basis(ell, u)[0] for u in range(self.Bnum)]
            tu = self.Hlev[ell]["tu"]
            self.baseC22_cache[ell] = [np.stack([by_u[u][i] for u in range(self.Bnum)]) for i in range(self.r * tu)]
        return self.baseC22_cache[ell]

    def get_baseZ22_arr(self, ell, xbits):
        xkey = (int(ell), tuple(int(b) for b in xbits))
        if xkey not in self.baseZ22_cache:
            by_u = [self.get_ZM_basis(ell, u, xbits) for u in range(self.Bnum)]
            tu = self.Hlev[ell]["tu"]
            self.baseZ22_cache[xkey] = [np.stack([by_u[u][i] for u in range(self.Bnum)]) for i in range(self.r * tu)]
        return self.baseZ22_cache[xkey]

    def _eval_bp_C_root(self, ell, j_out):
        """Streams backward C-evaluation without retaining O(T * W * Bnum) tables in RAM."""
        key = (int(ell), int(j_out))
        if key not in self.C_block_cache:
            T, _, i_list, tr0, tr1, labels = self.get_BP_fj(ell, j_out)
            C_base = self.get_baseC22_arr(ell)
            q, k = self.q, self.k
            CD_use = self.CD2 if ell == self.r else self.CD
            C_cur = np.mod(labels[:, None, None] * CD_use[None, :, :], q)
            shifts = np.arange(k, dtype=np.int64)[None, None, :]
            for s in range(T - 1, -1, -1):
                C0 = C_cur[tr0[s]]
                C1 = C_cur[tr1[s]]
                Mp = np.mod(C1 - C0, q)
                if not np.any(Mp):
                    C_cur = C0
                else:
                    alph = ((Mp[:, :, :, None] >> shifts) & 1).reshape(Mp.shape[0], self.Bnum)
                    Cm = np.mod(np.tensordot(alph, C_base[i_list[s]], axes=(1, 0)), q)
                    C_cur = np.mod(C0 + Cm, q)
            self.C_block_cache[key] = C_cur[0].copy()
        return self.C_block_cache[key]

    def get_C_block(self, ell, i_u, k_b):
        self._init_static(ell)
        return self._eval_bp_C_root(ell, i_u * self.lb + k_b)

    def get_C(self, ell):
        if ell not in self.Clev:
            self._init_static(ell)
            if ell > 1:
                lu, lb = self.Hlev[ell]["lu"], self.lb
                self.Clev[ell] = np.vstack([self._eval_bp_C_root(ell, j) for j in range(lu * lb)])
        return self.Clev[ell]

    def Z_block_act(self, ell, xbits, i_u, k_b):
        """Streams backward C-evaluation and extracts alpha ONLY along the active path[0..T]."""
        self._init_static(ell)
        baseZ = self.get_baseZ22_arr(ell, xbits)
        h = ell // self.r
        b_ch = [self.b_of(h, xbits[c * h:(c + 1) * h]) for c in range(self.r)]
        Wx = self.Wx_np(b_ch).astype(object)
        ZD_use = self.ZD2_act if ell == self.r else self.ZD_act
        ZD_Wx = ZD_use @ Wx
        yvals = self.y_of(ell, xbits)
        bx = self.b_of(ell, xbits)
        ux = list(xbits) + bx
        j_out = i_u * self.lb + k_b

        T, _, i_list, tr0, tr1, labels = self.get_BP_fj(ell, j_out)
        path = [0]
        for s in range(T):
            bval = int(yvals[i_list[s]]) & 1
            path.append(int(tr1[s][path[-1]] if bval else tr0[s][path[-1]]))

        C_base = self.get_baseC22_arr(ell)
        q, k = self.q, self.k
        CD_use = self.CD2 if ell == self.r else self.CD
        C_cur = np.mod(labels[:, None, None] * CD_use[None, :, :], q)
        shifts = np.arange(k, dtype=np.int64)[None, None, :]
        Zb = np.zeros((self.K_act, self.m_g), dtype=object)
        for s in range(T - 1, -1, -1):
            ws = path[s]
            Mp_ws = np.mod(C_cur[tr1[s][ws]] - C_cur[tr0[s][ws]], q)
            if np.any(Mp_ws):
                al_ws = ((Mp_ws[:, :, None] >> shifts) & 1).reshape(self.Bnum)
                it = i_list[s]
                for u in range(self.Bnum):
                    if al_ws[u]:
                        Zb = Zb + baseZ[it][u]
            if s > 0:
                C0 = C_cur[tr0[s]]
                C1 = C_cur[tr1[s]]
                Mp = np.mod(C1 - C0, q)
                if not np.any(Mp):
                    C_cur = C0
                else:
                    alph = ((Mp[:, :, :, None] >> shifts) & 1).reshape(Mp.shape[0], self.Bnum)
                    Cm = np.mod(np.tensordot(alph, C_base[i_list[s]], axes=(1, 0)), q)
                    C_cur = np.mod(C0 + Cm, q)

        fval = (int(ux[i_u]) * int(bx[k_b])) & 1
        return Zb + (ZD_Wx if fval else 0)

    def Z_L_act(self, ell, xbits):
        key = (int(ell), tuple(int(b) for b in xbits))
        if key in self.ZLcache:
            return self.ZLcache[key]
        self._init_static(ell)
        lu = self.Hlev[ell]["lu"]
        lb_e = self.lb_of(ell)
        if ell == 1:
            self.ZLcache[key] = np.zeros((lu * lb_e * self.K_act, self.m_g), dtype=object)
            return self.ZLcache[key]
        self.ZLcache[key] = np.vstack([self.Z_block_act(ell, xbits, j // lb_e, j % lb_e) for j in range(lu * lb_e)])
        return self.ZLcache[key]

    def recover_full_gadget_trapdoor(self, strict_diagnostics=False):
        n, q, k, m_com, m_g = self.n, self.q, self.k, self.m_com, self.m_g
        ell_raw = m_g * (m_com * m_g)
        ell = self.r
        while ell < ell_raw:
            ell *= self.r
        self._init_static(ell)
        CD_use = self.CD2 if ell == self.r else self.CD
        ZD_use = self.ZD2_act if ell == self.r else self.ZD_act
        if strict_diagnostics:
            assert np.count_nonzero(CD_use) > 0, "Degenerate CD == 0 (mod q) encountered!"
        self.cancel_nonzero = False

        gamma = {}
        for tp in range(k):
            for t in range(k):
                val = (1 << (tp + t)) % q
                gamma[(tp, t)] = [(val >> tau) & 1 for tau in range(k)]

        def x_idx(a, sp, u):
            return (sp * m_com + u) * m_g + a

        def b_idx(u, sp, t):
            return (sp * m_com + u) * k + t

        C_bilin = [np.zeros((n, m_com), dtype=np.int64) for _ in range(m_g)]
        terms_by_s = [[] for _ in range(m_g)]
        for r_i in range(n):
            for tau in range(k):
                s_idx = r_i * k + tau
                acc = np.zeros((n, m_com), dtype=np.int64)
                for tp in range(k):
                    a = r_i * k + tp
                    for sp in range(m_g):
                        for u in range(m_com):
                            for t in range(k):
                                if gamma[(tp, t)][tau]:
                                    xi = x_idx(a, sp, u)
                                    bi = b_idx(u, sp, t)
                                    terms_by_s[s_idx].append((xi, bi))
                                    acc = np.mod(acc + self.get_C_block(ell, xi, bi), q)
                C_bilin[s_idx] = acc

        Z_cols = []
        any_cancel_nonzero = False
        for s0 in range(m_g):
            C_blocks = [C_bilin[s].copy() for s in range(m_g)]
            C_blocks[s0] = np.mod(C_blocks[s0] + CD_use, q)
            CF = np.hstack(C_blocks)
            if strict_diagnostics:
                assert np.count_nonzero(CF) > 0, "Degenerate CF == 0 (mod q) encountered!"
            Cmat = Ginv_pad_batch_i64(CF[None, :, :], m_g, q)[0]
            xbits = Cmat.T.reshape(-1).tolist() + [0] * (ell - ell_raw)

            Vx = self.V(xbits)
            Vtilde = np.vstack([Vx[:, s:s + 1] for s in range(m_g)])
            if np.count_nonzero(np.mod(CF @ Vtilde, q)) > 0:
                any_cancel_nonzero = True
                self.cancel_nonzero = True

            h = ell // self.r
            b_ch = [self.b_of(h, xbits[c * h:(c + 1) * h]) for c in range(self.r)]
            Wx = self.Wx_np(b_ch).astype(object)
            ZD_Wx = ZD_use @ Wx
            z_col_act = np.zeros((self.K_act,), dtype=object)
            for s in range(m_g):
                Z_s_col = np.zeros((self.K_act,), dtype=object)
                if s == s0:
                    Z_s_col = Z_s_col + ZD_Wx[:, s]
                for (xi, bi) in terms_by_s[s]:
                    Z_s_col = Z_s_col + self.Z_block_act(ell, xbits, xi, bi)[:, s]
                z_col_act = z_col_act + Z_s_col
            Z_cols.append(self.o.expand_Z(z_col_act[:, None]))

        # These diagnostics are NOT theorem hypotheses: zero W/R, a zero
        # commitment, or identically-zero self-cancellation may still yield a
        # valid trapdoor. Standard tests assert them explicitly when present.
        if strict_diagnostics:
            assert any_cancel_nonzero, "Self-referential cancellation term CF * V_C was identically 0 (mod q)!"
        return np.hstack(Z_cols), ell


def trapdoor_norm_bound(o, r_arity):
    """Exact non-asymptotic upper bound of Theorem 3.8 Eq. (15) on ||Z_{F,C}||_inf."""
    mc, mg, k, q, r = o.m_com, o.m_g, o.k, o.q, int(r_arity)
    is_pow2 = (q & (q - 1)) == 0
    kappa = 1 if is_pow2 else k
    lb = mc * mg * k + 1
    Ns = mg * (lb ** r)
    Ns1 = mg * (2 ** r)
    if hasattr(o, "B_mx"):
        B_mx1 = o.B_mx(Ns1)
        B_mx = o.B_mx(Ns)
    elif isinstance(o, SuccinctWeeLemma5):
        B_T = max(maxabs_np(o.T_top), maxabs_np(o.T_bot))
        # Succinct T_top uses the padded gadget width m, not only m_g = n*k.
        base_f = B_T * (o.L0 ** 2) * o.m * kappa
        B_mx1 = base_f * (1 + ceil_log2_ratio(Ns1, 2 * mc))
        B_mx = base_f * (1 + ceil_log2_ratio(Ns, 2 * mc))
    else:
        B_mx1 = 1 + kappa * ceil_log2_ratio(Ns1, 2 * mc)
        B_mx = 1 + kappa * ceil_log2_ratio(Ns, 2 * mc)
    scan = sum(lb ** t for t in range(1, r + 1))
    scan1 = sum(2 ** t for t in range(1, r + 1))
    if is_pow2:
        T_r = 2 * k * scan
        T1 = 2 * k * scan1
    else:
        # High layers t >= k require zero reads and fold into the final
        # deterministic transition, so general q has T = 2(k+1)*scan too.
        T_r = 2 * (k + 1) * scan
        T1 = 2 * (k + 1) * scan1
    Lambda = T_r * mc * mg * k * (lb ** r)
    ell_raw = mc * (mg ** 2)
    h, pw = 1, r
    while pw < ell_raw:
        pw *= r
        h += 1
    B_r = (T1 * mc * mg + 1) * (2 ** r) * B_mx1
    return mc * (mg ** 2) * (k ** 2) * (Lambda ** (h - 1)) * (B_r + (2.0 / k) * B_mx) + (lb ** r) * B_mx


def uncached_trapdoor_norm_bound(o, r_arity):
    """Exact non-asymptotic upper bound of Remark 3.9 (uncached direct-M' variant)."""
    mc, mg, k, q, r = o.m_com, o.m_g, o.k, o.q, int(r_arity)
    is_pow2 = (q & (q - 1)) == 0
    kappa = 1 if is_pow2 else k
    lb = mc * mg * k + 1
    Ns = mg * (lb ** r)
    Ns1 = mg * (2 ** r)
    B_mx1 = o.B_mx(Ns1) if hasattr(o, "B_mx") else (1 + kappa * ceil_log2_ratio(Ns1, 2 * mc))
    B_mx = o.B_mx(Ns) if hasattr(o, "B_mx") else (1 + kappa * ceil_log2_ratio(Ns, 2 * mc))
    scan = sum(lb ** t for t in range(1, r + 1))
    scan1 = sum(2 ** t for t in range(1, r + 1))
    T_r = (2 * k * scan) if is_pow2 else (2 * (k + 1) * scan)
    T1 = (2 * k * scan1) if is_pow2 else (2 * (k + 1) * scan1)
    Lambda_dir = T_r * mg * (lb ** r)
    ell_raw = mc * (mg ** 2)
    h, pw = 1, r
    while pw < ell_raw:
        pw *= r
        h += 1
    B_r_dir = (T1 + 1) * (2 ** r) * B_mx1
    return mc * (mg ** 2) * (k ** 2) * (Lambda_dir ** (h - 1)) * (B_r_dir + (2.0 / mg) * B_mx) + (lb ** r) * B_mx


class UncachedDirectMPrimeAttack(DirectBilinearAttack):
    """
    Remark 3.9 uncached direct-M' variant: applies Steps 2-3 directly to each BP node's
    difference matrix M' without expanding into the B_num basis matrices {U_{i,j,tau}}.
    """

    def __init__(self, o, r_arity=2, bp_mode="bf_carry"):
        super().__init__(o, r_arity=r_arity, bp_mode=bp_mode)
        self._dir_CM_cache = {}
        self._dir_Cp_open_cache = {}

    def _direct_CM_for_wire(self, ell, wire_idx, Mp):
        key = (int(ell), int(wire_idx), Mp.tobytes())
        if key not in self._dir_CM_cache:
            self._init_static(ell)
            n, m_g, q, r = self.n, self.m_g, self.q, self.r
            H = self.Hlev[ell]
            tu, lb_ch, CM_blk = H["tu"], H["lb_ch"], H["CM_blk"]
            c, t_loc = divmod(int(wire_idx), tu)
            M_cur = lb_ch ** r
            N = self.Ns2 if ell == r else self.Ns
            Vmx = self.Vmx_2 if ell == r else self.Vmx_N
            Mt = np.mod(Mp @ Vmx, q)
            Ginv_all = Ginv_pad_batch_i64(Mt[None, :, :], m_g, q)[0]
            G_grid = Ginv_all.reshape(m_g, M_cur, m_g).transpose(1, 0, 2).reshape(*(lb_ch,) * r, m_g, m_g)
            axes_perm = [c] + [d for d in range(r) if d != c] + [r, r + 1]
            G_c = np.ascontiguousarray(G_grid.transpose(*axes_perm).reshape(lb_ch, lb_ch ** (r - 1), m_g, m_g))
            prod_c = np.mod(np.tensordot(CM_blk[t_loc], G_c, axes=([0, 3], [0, 2])), q)
            prod_unflat = prod_c.reshape(n, lb_ch, *(lb_ch,) * (r - 1), m_g)
            inv_axes = [0]
            other_pos = 2
            for d in range(r):
                if d == c:
                    inv_axes.append(1)
                else:
                    inv_axes.append(other_pos)
                    other_pos += 1
            inv_axes.append(r + 1)
            Cp = np.ascontiguousarray(prod_unflat.transpose(*inv_axes).reshape(n, N))
            C_out = self.o.Comm(Cp)[:, :self.m_com].copy()
            self._dir_CM_cache[key] = (C_out, Cp)
        return self._dir_CM_cache[key]

    def _direct_ZM_for_wire(self, ell, wire_idx, Mp, xbits):
        _, Cp = self._direct_CM_for_wire(ell, wire_idx, Mp)
        H = self.Hlev[ell]
        tu, lb_ch = H["tu"], H["lb_ch"]
        c, t_loc = divmod(int(wire_idx), tu)
        r, m_g, q, K_act = self.r, self.m_g, self.q, self.K_act
        h = ell // r
        x_ch = [xbits[d * h:(d + 1) * h] for d in range(r)]
        b_ch = [self.b_of(h, x_ch[d]) for d in range(r)]
        Zc = self.Z_L_act(h, x_ch[c])
        Zp = np.zeros((K_act, m_g), dtype=object)
        if np.any(Zc):
            M_cur = lb_ch ** r
            Vmx = self.Vmx_2 if ell == r else self.Vmx_N
            Mt = np.mod(Mp @ Vmx, q)
            Ginv_all = Ginv_pad_batch_i64(Mt[None, :, :], m_g, q)[0]
            Gnp = Ginv_all.reshape(m_g, M_cur, m_g).transpose(1, 0, 2).astype(object)
            G_sum_ac = [np.zeros((m_g, m_g), dtype=object) for _ in range(lb_ch)]
            for a_tup in itertools.product(range(lb_ch), repeat=r):
                pr_other = 1
                flat = 0
                for d_i in range(r):
                    flat = flat * lb_ch + a_tup[d_i]
                    if d_i != c:
                        pr_other &= b_ch[d_i][a_tup[d_i]]
                if pr_other:
                    G_sum_ac[a_tup[c]] = G_sum_ac[a_tup[c]] + Gnp[flat]
            for ac in range(lb_ch):
                if np.any(G_sum_ac[ac]):
                    s_blk = t_loc * lb_ch + ac
                    Zblk = Zc[s_blk * K_act:(s_blk + 1) * K_act, :]
                    if np.any(Zblk):
                        Zp = Zp + (Zblk @ G_sum_ac[ac])
        Wx = self.Wx_np(b_ch).astype(object)
        cp_key = Cp.tobytes()
        if cp_key not in self._dir_Cp_open_cache:
            self._dir_Cp_open_cache[cp_key] = self.o.Open_act(Cp)
        return Zp + (self._dir_Cp_open_cache[cp_key] @ Wx)

    def _eval_bp_C_root(self, ell, j_out):
        key = (int(ell), int(j_out))
        if key not in self.C_block_cache:
            T, _, i_list, tr0, tr1, labels = self.get_BP_fj(ell, j_out)
            q = self.q
            CD_use = self.CD2 if ell == self.r else self.CD
            C_cur = np.mod(labels[:, None, None] * CD_use[None, :, :], q)
            for s in range(T - 1, -1, -1):
                C0 = C_cur[tr0[s]]
                C1 = C_cur[tr1[s]]
                Mp = np.mod(C1 - C0, q)
                it = i_list[s]
                C_nxt = C0.copy()
                for w in range(Mp.shape[0]):
                    if np.any(Mp[w]):
                        Cm, _ = self._direct_CM_for_wire(ell, it, Mp[w])
                        C_nxt[w] = np.mod(C0[w] + Cm, q)
                C_cur = C_nxt
            self.C_block_cache[key] = C_cur[0].copy()
        return self.C_block_cache[key]

    def Z_block_act(self, ell, xbits, i_u, k_b):
        self._init_static(ell)
        h = ell // self.r
        b_ch = [self.b_of(h, xbits[c * h:(c + 1) * h]) for c in range(self.r)]
        Wx = self.Wx_np(b_ch).astype(object)
        ZD_use = self.ZD2_act if ell == self.r else self.ZD_act
        ZD_Wx = ZD_use @ Wx
        yvals = self.y_of(ell, xbits)
        bx = self.b_of(ell, xbits)
        ux = list(xbits) + bx
        j_out = i_u * self.lb + k_b

        T, _, i_list, tr0, tr1, labels = self.get_BP_fj(ell, j_out)
        path = [0]
        for s in range(T):
            bval = int(yvals[i_list[s]]) & 1
            path.append(int(tr1[s][path[-1]] if bval else tr0[s][path[-1]]))

        q = self.q
        CD_use = self.CD2 if ell == self.r else self.CD
        C_cur = np.mod(labels[:, None, None] * CD_use[None, :, :], q)
        Zb = np.zeros((self.K_act, self.m_g), dtype=object)
        for s in range(T - 1, -1, -1):
            ws = path[s]
            it = i_list[s]
            Mp_ws = np.mod(C_cur[tr1[s][ws]] - C_cur[tr0[s][ws]], q)
            if np.any(Mp_ws):
                Zb = Zb + self._direct_ZM_for_wire(ell, it, Mp_ws, xbits)
            if s > 0:
                C0 = C_cur[tr0[s]]
                C1 = C_cur[tr1[s]]
                Mp = np.mod(C1 - C0, q)
                C_nxt = C0.copy()
                for w in range(Mp.shape[0]):
                    if np.any(Mp[w]):
                        Cm, _ = self._direct_CM_for_wire(ell, it, Mp[w])
                        C_nxt[w] = np.mod(C0[w] + Cm, q)
                C_cur = C_nxt

        fval = (int(ux[i_u]) * int(bx[k_b])) & 1
        return Zb + (ZD_Wx if fval else 0)


def run_direct_Mprime_check(label, o, r_arity=2, bp_mode="bf_carry"):
    t0 = time.time()
    atk = UncachedDirectMPrimeAttack(o, r_arity=r_arity, bp_mode=bp_mode)
    Z_FC, ell_used = atk.recover_full_gadget_trapdoor(strict_diagnostics=True)
    B_obj = np.array([[int(x) for x in row] for row in o.B], dtype=object)
    assert np.array_equal(np.mod(B_obj @ Z_FC, o.q), np.mod(-o.G_tight.astype(object), o.q))
    zmax = maxabs_np(Z_FC)
    bnd = uncached_trapdoor_norm_bound(o, r_arity)
    assert zmax <= bnd, f"Direct-M' ||Z_FC||_inf={zmax} exceeded Remark 3.9 bound {bnd}"
    Szz = build_gadget_kernel_S(o.n, o.m_g, o.q)
    GinvB = Ginv_pad_batch_i64(o.B[None, :, :], o.m_g, o.q)[0].astype(object)
    K_Z = np.hstack([np.eye(o.K_rows, dtype=object) + Z_FC @ GinvB, -(Z_FC @ Szz)])
    assert np.array_equal(np.mod(B_obj @ K_Z, o.q), np.zeros((o.n, o.K_rows + o.m_g), dtype=object))
    from sage.all import QQ, matrix
    rk = matrix(QQ, [[int(x) for x in row] for row in K_Z]).rank()
    assert rk == o.K_rows
    print(
        f"[PASS] Remark 3.9 Uncached Direct-M' ({label}) [r={r_arity}, bp={bp_mode}]: "
        f"ell={ell_used}, ||Z_FC||_inf={zmax} ({zmax.bit_length()}b) <= {bnd:.0f}, "
        f"rank_Q(K)={rk}=={o.K_rows} ({time.time()-t0:.2f}s)",
        flush=True,
    )


def run_case(label, o, is_amr=False, r_arity=2, bp_mode="bf_carry", strict_diagnostics=False):
    t0 = time.time()
    atk = DirectBilinearAttack(o, r_arity=r_arity, bp_mode=bp_mode)
    n2, s2 = int(np.count_nonzero(atk.Vmx_2)), atk.Vmx_2.size
    nN, sN = int(np.count_nonzero(atk.Vmx_N)), atk.Vmx_N.size
    if strict_diagnostics:
        assert n2 > 0 and nN > 0, f"Degenerate zero Vmx on {label}"
    Z_FC, ell_used = atk.recover_full_gadget_trapdoor(strict_diagnostics=strict_diagnostics)
    B_obj = np.array([[int(x) for x in row] for row in o.B], dtype=object)
    G_obj = o.G_tight.astype(object)
    assert np.array_equal(np.mod(B_obj @ Z_FC, o.q), np.mod(-G_obj, o.q)), f"Trapdoor check FAILED on {label}"
    zmax_chk = maxabs_np(Z_FC)
    norm_bnd = trapdoor_norm_bound(o, r_arity)
    assert zmax_chk <= norm_bnd, f"||Z_FC||_inf={zmax_chk} exceeded Theorem 3.8 bound {norm_bnd}"

    # Full-rank kernel matrix K over Z
    Szz = build_gadget_kernel_S(o.n, o.m_g, o.q)
    GinvB = Ginv_pad_batch_i64(o.B[None, :, :], o.m_g, o.q)[0].astype(object)
    N = o.K_rows
    K_Z = np.hstack([np.eye(N, dtype=object) + Z_FC @ GinvB, -(Z_FC @ Szz)])
    assert np.array_equal(np.mod(B_obj @ K_Z, o.q), np.zeros((o.n, N + o.m_g), dtype=object))
    if N <= 300:
        from sage.all import QQ, matrix
        rk = matrix(QQ, [[int(x) for x in row] for row in K_Z]).rank()
        assert rk == N
        rk_str = f"rank_Q(K)={rk}=={N}"
    else:
        # Certify rank_Q(K) = N directly via sparse Gaussian elimination over F_p
        # (since rank_Q(K) >= rank_{F_p}(K) = N), and also check |det(S)| = q^n.
        from sage.all import GF, QQ, matrix
        p_cert = 1_000_000_007
        entries = {}
        for r_i in range(N):
            row = K_Z[r_i]
            for c_j in range(N + o.m_g):
                v = int(row[c_j]) % p_cert
                if v:
                    entries[(r_i, c_j)] = v
        rk = matrix(GF(p_cert), N, N + o.m_g, entries, sparse=True).rank()
        assert rk == N
        det_S = int(matrix(QQ, [[int(x) for x in row] for row in Szz]).det())
        assert abs(det_S) == o.q ** o.n
        rk_str = f"rank_Q(K)={rk}=={N}"

    # Universal master-key cancellation check
    rng = np.random.default_rng(999)
    T_g = -Z_FC
    p_col = rng.integers(0, o.q, size=(o.n, 2), dtype=np.int64)
    D1 = T_g @ Ginv_pad_batch_i64(p_col[None, :, :], o.m_g, o.q)[0].astype(object)
    assert np.array_equal(np.mod(B_obj @ D1, o.q), np.mod(p_col.astype(object), o.q))

    extra = ""
    if is_amr:
        U_ext = rng.integers(0, o.q, size=(o.n, 5), dtype=np.int64).astype(object)
        z0 = next(K_Z[:, j] for j in range(N + o.m_g) if any(int(K_Z[rw, j]) != 0 for rw in range(N)))
        w_ext = np.concatenate([z0, np.zeros(5, dtype=object)])
        assert np.array_equal(np.mod(np.hstack([B_obj, U_ext]) @ w_ext, o.q), np.zeros(o.n, dtype=object))
        extra = " + ExtDSIS"

    zmax, kmax = maxabs_np(Z_FC), maxabs_np(K_Z)
    print(
        f"[PASS] {label}{extra} [r={r_arity}, bp={bp_mode}]\n"
        f"       Vmx_2 nnz={n2}/{s2} ({100*n2/s2:.0f}%), Vmx_N nnz={nN}/{sN} ({100*nN/sN:.0f}%), "
        f"ell={ell_used}, ||Z_FC||_inf={zmax} ({zmax.bit_length()}b), {rk_str}, "
              f"||K||_inf={kmax}, nonzero_cancellation={getattr(atk, 'cancel_nonzero', False)} ({time.time()-t0:.2f}s)",
        flush=True,
    )


if __name__ == "__main__":
    import gc
    print("========================================================================")
    print("CHECK B: Direct Column-Wise Bilinear Diagonalization (Strictly over Z)")
    print("========================================================================")
    # All 15 standard non-degenerate end-to-end runs assert strict_diagnostics=True
    # (nonzero Vmx_2, Vmx_N, C_D, C_F, and nonzero self-referential cancellation);
    # the three zero-W/R boundary cases explicitly exercise vanishing diagnostics.
    run_case("Square-block Decomposed q=2 (n=1,m=2,L=8, Gaussian R)", DecomposedCommit(1, 2, 2, 8, R_mode="gaussian", seed=3), r_arity=2, bp_mode="bf_carry", strict_diagnostics=True); gc.collect()
    run_case("Square-block Decomposed q=2 (n=1,m=2,L=8, UNIFORM R)", DecomposedCommit(1, 2, 2, 8, R_mode="uniform", seed=3), r_arity=2, bp_mode="bf_carry", strict_diagnostics=True); gc.collect()
    o_base = DecomposedCommit(1, 2, 2, 8, R_mode="uniform", seed=3)
    o32 = DecomposedCommit(1, 2, 2, 32, R_mode="uniform", seed=3, W0_override=o_base.W0, R0_override=o_base.R0)
    run_case("Square-block Decomposed q=2 (n=1,m=2,L=32=8m^2, UNIFORM R)", o32, r_arity=2, bp_mode="bf_carry", strict_diagnostics=True); del o32, o_base; gc.collect()
    run_case("Square-block Decomposed q=3 PRIME (n=1,m=2,L=8, UNIFORM R)", DecomposedCommit(1, 2, 3, 8, R_mode="uniform", seed=1), r_arity=2, bp_mode="mod_acc", strict_diagnostics=True); gc.collect()
    run_case("Square-block Decomposed q=4 COMPOSITE (n=1,m=2,L=8, UNIFORM R)", DecomposedCommit(1, 2, 4, 8, R_mode="uniform", seed=1), r_arity=2, bp_mode="bf_carry", strict_diagnostics=True); gc.collect()
    run_case("Square-block Decomposed TERNARY r=3 q=2 (n=2,m=2,L=8, UNIFORM R)", DecomposedCommit(2, 2, 2, 8, R_mode="uniform", seed=2), r_arity=3, bp_mode="bf_carry", strict_diagnostics=True); gc.collect()
    run_case("AMR Rectangular DSample q=2 (k=1,m_AMR=2,n_AMR=1,t=4, UNIFORM B_g)", AMRRectangularCommit(1, 2, 2, R_mode="uniform", seed=4), is_amr=True, r_arity=2, bp_mode="bf_carry", strict_diagnostics=True); gc.collect()
    run_case("AMR Rectangular DSample q=3 PRIME Dual-Carry BF-BP (k=1,m_AMR=1,n_AMR=2,t=4)", AMRRectangularCommit(1, 1, 3, R_mode="uniform", seed=6), is_amr=True, r_arity=2, bp_mode="bf_carry", strict_diagnostics=True); gc.collect()
    run_case("AMR Rectangular DSample TERNARY r=3 q=3 PRIME (k=1,m_AMR=1,n_AMR=2,t=4)", AMRRectangularCommit(1, 1, 3, R_mode="uniform", seed=6), is_amr=True, r_arity=3, bp_mode="mod_acc", strict_diagnostics=True); gc.collect()
    run_case("AMR Rectangular DSample q=3 PRIME (k=1,m_AMR=3,n_AMR=2,t=12, UNIFORM B_g)", AMRRectangularCommit(1, 3, 3, R_mode="uniform", seed=1), is_amr=True, r_arity=2, bp_mode="mod_acc", strict_diagnostics=True); gc.collect()
    run_case("Uniform-B 2m^2-Succinct q=2 (Wee25a Lem 5, genuine short T)", SuccinctWeeLemma5(1, 2, 2, seed=6), r_arity=2, bp_mode="bf_carry", strict_diagnostics=True); gc.collect()
    run_case("Uniform-B 2m^2-Succinct q=3 PRIME (Wee25a Lem 5, genuine short T)", SuccinctWeeLemma5(1, 2, 3, seed=4), r_arity=2, bp_mode="mod_acc", strict_diagnostics=True); gc.collect()
    run_case("Uniform-B 2m^2-Succinct q=4 COMPOSITE (Wee25a Lem 5, genuine short T)", SuccinctWeeLemma5(1, 2, 4, seed=6), r_arity=2, bp_mode="bf_carry", strict_diagnostics=True); gc.collect()
    # Boundary/distribution diagnostics are useful tests but not theorem hypotheses.
    q0 = 3
    zero_R = DecomposedCommit(1, 2, q0, 8, R_mode="zero", seed=30)
    run_case("Decomposed ZERO R (diagnostics permitted to vanish)", zero_R,
             r_arity=2, bp_mode="bf_carry", strict_diagnostics=False); gc.collect()
    zero_W = DecomposedCommit(1, 2, q0, 8, R_mode="uniform", seed=31,
                              W0_override=np.zeros((1, 16), dtype=np.int64))
    run_case("Decomposed ZERO W (commitments may vanish)", zero_W,
             r_arity=2, bp_mode="bf_carry", strict_diagnostics=False); gc.collect()
    zero_WR = DecomposedCommit(1, 2, q0, 8, R_mode="zero", seed=32,
                               W0_override=np.zeros((1, 16), dtype=np.int64))
    run_case("Decomposed ZERO W and R (full diagnostically degenerate family)", zero_WR,
             r_arity=2, bp_mode="bf_carry", strict_diagnostics=False); gc.collect()
    run_case("AMR Rectangular DSample deeper q=5 end-to-end mod-acc BP",
             AMRRectangularCommit(1, 1, 5, R_mode="uniform", seed=33),
             is_amr=True, r_arity=2, bp_mode="mod_acc", strict_diagnostics=True); gc.collect()
    # Remark 3.9 uncached direct-M' end-to-end checks (power-of-2, ternary r=3, and prime dual-carry)
    run_direct_Mprime_check("Decomposed q=2, L=8, UNIFORM R", DecomposedCommit(1, 2, 2, 8, R_mode="uniform", seed=3), r_arity=2, bp_mode="bf_carry"); gc.collect()
    run_direct_Mprime_check("Decomposed TERNARY r=3 q=2, n=2, m=2, L=8, UNIFORM R", DecomposedCommit(2, 2, 2, 8, R_mode="uniform", seed=2), r_arity=3, bp_mode="bf_carry"); gc.collect()
    run_direct_Mprime_check("AMR Rect q=3 PRIME Dual-Carry BF-BP, t=4", AMRRectangularCommit(1, 1, 3, R_mode="uniform", seed=6), r_arity=2, bp_mode="bf_carry"); gc.collect()
    # Full dual-carry at q=5 is deliberately opt-in: its many distinct
    # medium-width transition tables are substantially more expensive than the
    # default small-state suite. Activate with RUN_DEEP_Q5=1 ./run_all.sh.
    if os.environ.get("RUN_DEEP_Q5") == "1":
        run_case("AMR Rectangular DSample deeper q=5 dual-carry BF-BP (opt-in stress)",
                 AMRRectangularCommit(1, 1, 5, R_mode="uniform", seed=33),
                 is_amr=True, r_arity=2, bp_mode="bf_carry", strict_diagnostics=False); gc.collect()
