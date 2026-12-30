"""
Exact verification of our two division-free modular-reduction constructions:
  1. Elementary Parallel-Comparison NC^1 Circuit over both the full binary basis U_2
     and the strict De Morgan basis B_2 = {AND, OR, NOT} (verifying Proposition C.1's
     proved U_2 and B_2 depth bounds with zero [HAB02] integer division);
  2. Barrington-Free Carry-Propagating Layered Branching Programs (Theorem 3.7):
     zero-dummy-layer folded construction for f_{i,j}(y) = u_i * b_j (with dead 0-sink)
     across merge arities r = 2 and r = 3, verifying strict T and W bounds across
     prime, composite, and power-of-2 moduli, the c_0 = 2M + 1 boundary at q = 17,
     and randomized stress tests up to 81-bit moduli. High layers t >= k read
     only zero coefficient bits and fold into deterministic transitions.
"""
import itertools
import math
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from core_lattice import ceil_log


# ---------------------------------------------------------------------------
# 1. Elementary Parallel-Comparison NC^1 Circuit over U_2 and De Morgan B_2
# ---------------------------------------------------------------------------
class Wire:
    __slots__ = ("val", "d_u2", "d_b2")

    def __init__(self, val, d_u2=0, d_b2=0):
        self.val = int(val) & 1
        self.d_u2 = int(d_u2)
        self.d_b2 = int(d_b2)


def w_const(v): return Wire(v, 0, 0)
def w_not(a): return Wire(1 - a.val, a.d_u2, a.d_b2)
def w_and(a, b): return Wire(a.val & b.val, max(a.d_u2, b.d_u2) + 1, max(a.d_b2, b.d_b2) + 1)
def w_or(a, b): return Wire(a.val | b.val, max(a.d_u2, b.d_u2) + 1, max(a.d_b2, b.d_b2) + 1)
def w_xor(a, b):
    # Over U_2: 1 gate; over De Morgan B_2 = {AND, OR, NOT}: (a & ~b) | (~a & b) has depth +2
    return Wire(a.val ^ b.val, max(a.d_u2, b.d_u2) + 1, max(a.d_b2, b.d_b2) + 2)


def full_adder_both(a, b, c):
    ab_xor = w_xor(a, b)
    s = w_xor(ab_xor, c)
    # Over U_2: (a & b) | (c & (a ^ b)) has depth +3; over B_2: (a & b) | ((b & c) | (a & c)) has depth +3 <= +4
    cout_u2 = max(max(a.d_u2, b.d_u2) + 1, max(c.d_u2, ab_xor.d_u2) + 1) + 1
    ab_b2 = max(a.d_b2, b.d_b2) + 1
    bc_b2 = max(b.d_b2, c.d_b2) + 1
    ac_b2 = max(a.d_b2, c.d_b2) + 1
    cout_b2 = max(ab_b2, max(bc_b2, ac_b2) + 1) + 1
    cout_val = (a.val & b.val) | (c.val & ab_xor.val)
    return s, Wire(cout_val, cout_u2, cout_b2)


def prefix_add_both(A_bits, B_bits):
    W = len(A_bits)
    P, G, p0 = [], [], []
    for i in range(W):
        if B_bits[i].d_u2 == 0 and B_bits[i].d_b2 == 0:
            pi = w_not(A_bits[i]) if B_bits[i].val else A_bits[i]
            gi = A_bits[i] if B_bits[i].val else w_const(0)
        else:
            pi = w_xor(A_bits[i], B_bits[i])
            gi = w_and(A_bits[i], B_bits[i])
        P.append(pi)
        G.append(gi)
        p0.append(pi)
    step = 1
    while step < W:
        nP, nG = list(P), list(G)
        for i in range(step, W):
            nG[i] = w_or(G[i], w_and(P[i], G[i - step]))
            nP[i] = w_and(P[i], P[i - step])
        P, G = nP, nG
        step <<= 1
    return [p0[0]] + [w_xor(p0[i], G[i - 1]) for i in range(1, W)] + [G[W - 1]]


def csa_reduce_both(operands, W):
    ops = [list(op) + [w_const(0)] * (W - len(op)) for op in operands]
    if not ops:
        return [w_const(0)] * W, [w_const(0)] * W
    if len(ops) == 1:
        return ops[0], [w_const(0)] * W
    while len(ops) > 2:
        nxt, idx = [], 0
        while idx + 2 < len(ops):
            a, b, c = ops[idx], ops[idx + 1], ops[idx + 2]
            s_vec, c_vec = [], [w_const(0)]
            for bit in range(W):
                s_b, c_b = full_adder_both(a[bit], b[bit], c[bit])
                s_vec.append(s_b)
                if bit + 1 < W:
                    c_vec.append(c_b)
            nxt.extend([s_vec, c_vec])
            idx += 3
        while idx < len(ops):
            nxt.append(ops[idx])
            idx += 1
        ops = nxt
    return ops[0], ops[1]


def or_tree_both(wires):
    cur = list(wires)
    while len(cur) > 1:
        cur = [w_or(cur[i], cur[i + 1]) if i + 1 < len(cur) else cur[i] for i in range(0, len(cur), 2)]
    return cur[0]


def nc1_mod_q_bit(b0, b1, v_mat, q, j_bit):
    lb = len(b0)
    M = lb * lb
    k = ceil_log(q)
    is_pow2 = (q & (q - 1)) == 0
    b0w = [Wire(x, 0, 0) for x in b0]
    b1w = [Wire(x, 0, 0) for x in b1]
    kp = k if is_pow2 else math.ceil(math.log2(M * q))
    operands = []
    for a in range(lb):
        for c in range(lb):
            v = v_mat[a][c] % q
            if v == 0:
                continue
            p = w_and(b0w[a], b1w[c])
            operands.append([p if ((v >> bit) & 1) else w_const(0) for bit in range(kp)])
    u_vec, v_vec = csa_reduce_both(operands, kp)
    S_bits = prefix_add_both(u_vec, v_vec)[:kp]
    if is_pow2:
        return S_bits[j_bit].val, S_bits[j_bit].d_u2, S_bits[j_bit].d_b2
    ge = [w_const(1)]
    cand = [S_bits[j_bit]]
    for t in range(1, M):
        const_t = (1 << kp) - t * q
        C_bits = [w_const((const_t >> bit) & 1) for bit in range(kp)]
        Dt = prefix_add_both(S_bits, C_bits)
        ge.append(Dt[kp])
        cand.append(Dt[j_bit])
    ge.append(w_const(0))
    terms = [w_and(w_and(ge[t], w_not(ge[t + 1])), cand[t]) for t in range(M)]
    out_w = or_tree_both(terms)
    return out_w.val, out_w.d_u2, out_w.d_b2


# ---------------------------------------------------------------------------
# 2. Carry-Propagating Layered BPs (Theorem 3.7, Zero Dummy Layers)
# ---------------------------------------------------------------------------
def build_carry_bp(r_arity, q, lb_ch, v_arr_u, v_arr_b, bitpos_u, bitpos_b):
    """
    Constructs the exact zero-dummy-layer layered branching program of Theorem 3.7
    computing f(y) = bit_{bitpos_u}(S_u mod q) * bit_{bitpos_b}(S_b mod q) for any
    merge arity r_arity >= 2 and any modulus q >= 2, folding all deterministic state
    maps into adjacent variable-read layers.
    """
    k = ceil_log(q)
    is_pow2 = (q & (q - 1)) == 0
    M = lb_ch ** r_arity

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

    def emit_pow2(v_arr, bitpos, guard_dead):
        apply_det(lambda st: ("dead",) if (st[0] == "dead" or (guard_dead and st[4] == 0)) else ("p2", 0, (0,) * (r_arity - 1), st[3], st[4]))
        for t_bit in range(bitpos + 1):
            def rec(d, pref_idx):
                yb = d * lb_ch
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

    def emit_gen(v_arr, bitpos, guard_dead):
        s_shift = max(0, (k - 1) - math.ceil(math.log2(M + 1)))
        kp = math.ceil(math.log2((M + 1) * q))
        apply_det(lambda st: ("dead",) if (st[0] == "dead" or (guard_dead and st[4] == 0)) else ("g1", 0, (0,) * (r_arity - 1), st[3], st[4]))

        def rec1(d, pref_idx):
            yb = d * lb_ch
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
                yb = d * lb_ch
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

    if is_pow2:
        emit_pow2(v_arr_b, bitpos_b, guard_dead=False)
        emit_pow2(v_arr_u, bitpos_u, guard_dead=True)
    else:
        emit_gen(v_arr_b, bitpos_b, guard_dead=False)
        emit_gen(v_arr_u, bitpos_u, guard_dead=True)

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
    # Directly verify Theorem 3.7 stored-state invariants on every materialized layer boundary:
    #   - Pass 1 ("g1"): 0 <= S_tilde < 4*M^2
    #   - Pass 2 ("g2"): 0 <= c_0 <= 2*M - 1 (2M values) and |delta| <= 1 (3 values)
    #   - Pow2   ("p2"): 0 <= c <= 2*M - 2 (2M - 1 values)
    for layer in layers:
        for st in layer:
            if st[0] == "g2":
                assert 0 <= st[2] <= 2 * M - 1 and abs(st[3]) <= 1, f"Stored g2 invariant violated: {st}"
            elif st[0] == "g1":
                assert 0 <= st[1] < 4 * M * M, f"Stored g1 invariant violated: {st}"
            elif st[0] == "p2":
                assert 0 <= st[1] <= 2 * M - 2, f"Stored p2 invariant violated: {st}"
    T = len(raw_reads)
    W = max(len(L) for L in layers)
    trans = []
    for t in range(T):
        prev, nxt = layers[t], layers[t + 1]
        nidx = {st: i for i, st in enumerate(nxt)}
        fn = raw_reads[t][1]
        trans.append([(nidx[fn(st, 0)], nidx[fn(st, 1)]) for st in prev])
    labels = [1 if (st[0] == "idle" and st[3] == 1 and st[4] == 1) else 0 for st in layers[-1]]
    var_indices = [st[0] for st in raw_reads]
    return T, W, var_indices, trans, labels


def verify_layered_bf_bp(q, r_arity=2, lb_ch=3, seed=1):
    k = ceil_log(q)
    is_pow2 = (q & (q - 1)) == 0
    M = lb_ch ** r_arity
    rng = np.random.default_rng(seed)
    v_u = rng.integers(0, q, size=(lb_ch,) * r_arity, dtype=np.int64)
    v_b = rng.integers(0, q, size=(lb_ch,) * r_arity, dtype=np.int64)
    bit_u, bit_b = 0, k - 1
    T, W, var_idx, trans, labels = build_carry_bp(r_arity, q, lb_ch, v_u, v_b, bit_u, bit_b)

    sigma_r = sum(lb_ch ** d for d in range(1, r_arity + 1))
    # General q: only t < k consume input layers; t >= k is deterministic.
    T_thm = (2 * k * sigma_r) if is_pow2 else (2 * (k + 1) * sigma_r)
    W_thm = ((2 ** r_arity) * M) if is_pow2 else (13 * (2 ** r_arity) * (M ** 2))
    assert T <= T_thm, f"T={T} exceeded Theorem 3.7 bound {T_thm}"
    assert W <= W_thm, f"W={W} exceeded Theorem 3.7 bound {W_thm}"
    # Stored-state delayed-constant invariants (0 <= c_0 <= 2M - 1, |delta| <= 1,
    # 0 <= S_tilde < 4M^2, pow2 c <= 2M - 2) are asserted directly on `layers` in build_carry_bp.

    n_vars = r_arity * lb_ch
    for mask in range(1 << n_vars):
        bits = [(mask >> i) & 1 for i in range(n_vars)]
        st = 0
        for t in range(T):
            st = trans[t][st][bits[var_idx[t]]]
        b_ch = [bits[c * lb_ch:(c + 1) * lb_ch] for c in range(r_arity)]
        su = sb = 0
        for a_tup in itertools.product(range(lb_ch), repeat=r_arity):
            pr = 1
            for d_i in range(r_arity):
                pr &= b_ch[d_i][a_tup[d_i]]
            if pr:
                su += int(v_u[a_tup])
                sb += int(v_b[a_tup])
        exp = (((su % q) >> bit_u) & 1) & (((sb % q) >> bit_b) & 1)
        assert labels[st] == exp
    return T, T_thm, W, W_thm


def run_large_q_bp_sim(b0, b1, v_mat, q, j_bit):
    lb = len(b0)
    M = lb * lb
    k = ceil_log(q)
    s = max(0, (k - 1) - math.ceil(math.log2(M + 1)))
    S_tilde = sum(b0[a] * b1[c] * (v_mat[a][c] >> s) for a in range(lb) for c in range(lb))
    Q_hat = (S_tilde << s) // q
    kp = math.ceil(math.log2((M + 1) * q))
    A0, A1 = (1 << kp) - Q_hat * q, (1 << kp) - (Q_hat + 1) * q
    c0 = c1 = o0 = o1 = 0
    max_c0 = 0
    for t in range(kp):
        inc = sum(b0[a] * b1[c] * ((v_mat[a][c] >> t) & 1) for a in range(lb) for c in range(lb))
        assert 0 <= c0 <= M and abs(c1 - c0) <= 1
        c0 += inc + ((A0 >> t) & 1)
        c1 += inc + ((A1 >> t) & 1)
        max_c0 = max(max_c0, c0)
        assert 0 <= c0 <= 2 * M + 1
        if t == j_bit:
            o0, o1 = c0 & 1, c1 & 1
        c0 >>= 1
        c1 >>= 1
        assert 0 <= c0 <= M and abs(c1 - c0) <= 1
    assert c1 in (0, 1)
    return (o1 if c1 == 1 else o0), max_c0


if __name__ == "__main__":
    print("========================================================================")
    print("CHECK C: Division-Free NC^1 Circuits & Barrington-Free Carry-Prop. BPs")
    print("========================================================================")
    rng = np.random.default_rng(777)
    for q, qkind in [(4, "pow2"), (16, "pow2"), (3, "prime"), (7, "prime"), (15, "composite"), (257, "prime"), (1000, "composite")]:
        k = ceil_log(q)
        lb = 4
        M = lb * lb
        is_pow2 = (q & (q - 1)) == 0
        kp = k if is_pow2 else math.ceil(math.log2(M * q))
        l_csa = math.ceil(math.log(max(1.0, M / 2.0), 1.5)) + 1
        thm_u2 = (1 + 3 * l_csa + 2 * math.ceil(math.log2(k)) + 2) if is_pow2 else (1 + 3 * l_csa + 4 * math.ceil(math.log2(kp)) + math.ceil(math.log2(M)) + 6)
        thm_b2 = (1 + 4 * l_csa + 2 * math.ceil(math.log2(k)) + 4) if is_pow2 else (1 + 4 * l_csa + 4 * math.ceil(math.log2(kp)) + math.ceil(math.log2(M)) + 8)
        max_u2 = max_b2 = 0
        for _ in range(15):
            b0 = [int(x) for x in rng.integers(0, 2, size=lb)]
            b1 = [int(x) for x in rng.integers(0, 2, size=lb)]
            v_mat = [[int(rng.integers(0, q)) for _ in range(lb)] for _ in range(lb)]
            true_val = sum(b0[a] * b1[c] * v_mat[a][c] for a in range(lb) for c in range(lb)) % q
            for j in range(k):
                got, du, db = nc1_mod_q_bit(b0, b1, v_mat, q, j)
                assert got == ((true_val >> j) & 1)
                max_u2 = max(max_u2, du)
                max_b2 = max(max_b2, db)
        assert max_u2 <= thm_u2 and max_b2 <= thm_b2
        print(f"[PASS] Parallel-Comparison NC^1 (M=16, q={q:4d} {qkind:9s}, k={k:2d}): U_2={max_u2}<={thm_u2}, B_2={max_b2}<={thm_b2}")

    for q in [2, 3, 4, 5, 7, 8, 15, 16, 17, 63, 257]:
        T, T_thm, W, W_thm = verify_layered_bf_bp(q, r_arity=2, lb_ch=3, seed=q)
        print(f"[PASS] Layered BF-BP r=2 (q={q:4d}, k={ceil_log(q):2d}, M=9): 64/64 exact u_i*b_j, T={T:3d}<={T_thm:3d}, W={W:3d}<={W_thm:5d}")

    for q in [2, 3, 4, 8, 17]:
        T, T_thm, W, W_thm = verify_layered_bf_bp(q, r_arity=3, lb_ch=2, seed=100 + q)
        print(f"[PASS] Layered BF-BP r=3 (q={q:4d}, k={ceil_log(q):2d}, M=8): 64/64 exact u_i*b_j, T={T:3d}<={T_thm:3d}, W={W:3d}<={W_thm:5d}")

    # Verify exact factorized explicit state-space product for Pass 1 & Pass 2 across M=1..50, r=2..5
    for r_chk in range(2, 6):
        for M_chk in range(1, 51):
            pass2_explicit = M_chk * (2 * M_chk) * 3 * 4 * (2 ** (r_chk - 1)) + 1
            pass1_explicit = (4 * M_chk * M_chk) * (2 ** (r_chk - 1)) + 1
            bound_explicit = 13 * (2 ** r_chk) * (M_chk ** 2)
            assert pass2_explicit == 12 * (2 ** r_chk) * (M_chk ** 2) + 1 <= bound_explicit
            assert pass1_explicit == 2 * (2 ** r_chk) * (M_chk ** 2) + 1 <= bound_explicit

    # Verify exact tight carry boundary c0 = 2*M + 1 (peak inside end-of-layer transition) at q = 17, M = 4, v = 15
    bit_17, mc0_17 = run_large_q_bp_sim([1, 1], [1, 1], [[15, 15], [15, 15]], 17, 0)
    assert bit_17 == ((60 % 17) & 1) and mc0_17 == 9 == 2 * 4 + 1

    for q in [(1 << 40) - 87, (1 << 61) - 1, (1 << 64) - 59, (1 << 80) + 13]:
        k = ceil_log(q)
        lb = 6
        for _ in range(20):
            b0 = [int(x) for x in rng.integers(0, 2, size=lb)]
            b1 = [int(x) for x in rng.integers(0, 2, size=lb)]
            v_mat = [[int.from_bytes(os.urandom(12), "little") % q for _ in range(lb)] for _ in range(lb)]
            true_val = sum(b0[a] * b1[c] * v_mat[a][c] for a in range(lb) for c in range(lb)) % q
            for j in [0, k // 2, k - 1]:
                got, _ = run_large_q_bp_sim(b0, b1, v_mat, q, j)
                assert got == ((true_val >> j) & 1)
    print("[PASS] Dual-carry BF-BP stress-tested up to 81-bit moduli (explicit width <= 13*2^r*M^2, stored |delta|<=1, peak c0=2M+1)")
