"""
Algebraic foundations, tight Wee Lemma 9 row-sparsity, closed-form integer LWE
secret recovery (prime and composite q), and the L=1 plain-SIS/LWE equivalence
(prime and CRT composite q).
"""
import math
import os
import sys
import numpy as np
from sage.all import ZZ, QQ, Zmod, matrix, vector, factor

HERE = os.path.dirname(os.path.abspath(__file__))
for p in [HERE, os.getcwd()]:
    if os.path.exists(os.path.join(p, "core_lattice.py")) and p not in sys.path:
        sys.path.insert(0, p)
from core_lattice import (
    ceil_log, ceil_log2_ratio, gadget_i64, build_gadget_kernel_S, make_J_i64,
    BatchedWeeLemma9, maxabs_np, Ginv_pad_np
)

print("========================================================================")
print("CHECK A: Algebraic Foundations, Tight Bounds, S^-1 LWE, L=1 Equivalence")
print("========================================================================")

# 1. Full-rank gadget kernel S across prime, odd-composite, smooth, power-of-2 q
#    including exact equality m = n*ceil(log2 q)
for (n, m, q) in [(1, 1, 2), (2, 4, 3), (2, 4, 4), (2, 8, 15), (3, 12, 16), (2, 10, 30), (2, 12, 63), (2, 16, 256), (2, 18, 257)]:
    k = ceil_log(q)
    G = gadget_i64(n, m, q).astype(object)
    S = build_gadget_kernel_S(n, m, q)
    assert np.array_equal(np.mod(G @ S, q), np.zeros((n, m), dtype=object))
    S_Q = matrix(QQ, [[int(x) for x in row] for row in S])
    assert S_Q.rank() == m
    assert abs(int(S_Q.det())) == q ** n
    max_col_l1 = max(sum(abs(int(S[r, c])) for r in range(m)) for c in range(m))
    assert max_col_l1 <= k + 1
print("[PASS] 1. Gadget kernel S: G*S=0 (mod q), |det(S)|=q^n, rank=m, max col L1 <= k+1 (all q, incl. m=nk)")

# 2. Exact J_{2m} row-sparsity & tight Wee Lemma 9 norm bound with UNIFORM R
for (n, m, q) in [(1, 2, 2), (1, 3, 4), (1, 4, 8), (1, 2, 3), (1, 3, 5), (1, 4, 7), (1, 5, 15), (2, 6, 6)]:
    k = ceil_log(q)
    kappa = 1 if (q & (q - 1)) == 0 else k
    J = make_J_i64(n, m, q, 2 * m)
    max_row_l1 = int(np.max(np.sum(np.abs(J), axis=1)))
    assert max_row_l1 <= kappa
    b = BatchedWeeLemma9(int(n), int(m), int(q), R_mode="uniform", seed=int(17))
    for mult in [1, 2, 4, 8]:
        N = int(2 * m * mult)
        U = np.random.default_rng(int(200 + N + q)).integers(0, int(q), size=(int(n), N), dtype=np.int64)
        C, Z = b.comm_open_padded(U)
        lvls = ceil_log2_ratio(N, 2 * m)
        bound = 1 + kappa * lvls
        assert maxabs_np(Z) <= bound
print("[PASS] 2. Exact J_{2m} row-sparsity (<=1 pow2, <=k gen) & tight ||Z_M||_inf <= 1 + kappa*ceil(log2(N/2m)) (UNIFORM R)")

# 2b. Large-q exactness regression: at q=8589934583 k=33; Ma @ GL's
# intermediate in the last gadget block reaches 2^63 before reduction.
q_big = 8589934583
k_big = ceil_log(q_big)
# Only one block is needed to expose the overflow; using Lmat=2*k_big would
# allocate a 71874 x 2178 int64 J matrix (~1.25 GB) unnecessarily.
J_big = make_J_i64(1, k_big, q_big, 1)
a_big = k_big - 1
for tau in range(k_big):
    expected = ((1 << (a_big + tau)) % q_big)
    got = sum(int(J_big[a_big * k_big + r, tau]) << r for r in range(k_big))
    assert got == expected, (tau, expected, got)
print(f"[PASS] 2b. Large-int64-boundary regression q={q_big}: Ma @ GL remains exact over Z before mod q")

# 3. Closed-form S^{-1} exact Search LWE secret recovery and direct ciphertext decryption
#    across prime, odd-composite, smooth-composite, and power-of-2 moduli.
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
    """Exact O(nk) sparse right-multiplication y^T * S over Z (<= 3k - 2 nonzeros per block)."""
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

rng = np.random.default_rng(int(2026))
for q, qkind in [(1009, "prime"), (1024, "power-of-2"), (1001, "odd-composite"), (960, "smooth-composite"), (65537, "Fermat-prime")]:
    q = int(q)
    n, k = int(3), int(ceil_log(q))
    m = int(n * k)
    K_cols = int(3 * m)
    G = gadget_i64(n, m, q).astype(object)
    S = build_gadget_kernel_S(n, m, q)
    S_inv = matrix(QQ, [[int(x) for x in row] for row in S]).inverse()
    # Construct B and a short gadget trapdoor Z_FC with B * Z_FC == -G (mod q)
    Z_FC = rng.integers(-1, 2, size=(K_cols, m), dtype=np.int64).astype(object)
    # Build B_left in Z_q^{n x m} via identity block in Z_FC (wlog first m rows of Z_FC = -I_m)
    Z_FC[:m, :] = -np.eye(m, dtype=object)
    B_right = rng.integers(0, q, size=(n, K_cols - m), dtype=np.int64).astype(object)
    B_left = np.mod(G + B_right @ Z_FC[m:, :], q)
    B = np.hstack([B_left, B_right])
    assert np.array_equal(np.mod(B @ Z_FC, q), np.mod(-G, q))
    # LWE sample v^T = s^T B + e^T mod q with ||e^T Z_FC||_inf < q / (2*(k+1))
    s = rng.integers(0, q, size=(1, n), dtype=np.int64).astype(object)
    e = rng.integers(-1, 2, size=(1, K_cols), dtype=np.int64).astype(object)
    e_tilde = -(e @ Z_FC)
    assert maxabs_np(e_tilde) < q / (2.0 * (k + 1))
    v = np.mod(s @ B + e, q)
    # Closed-form O(Knk) projection + O(nk) sparse S-multiplication and integer recovery (no rational S^{-1}):
    y = np.mod(-(v @ Z_FC), q)
    yS_sparse = mul_S_sparse(y, n, k, q)
    assert np.array_equal(yS_sparse, y @ S)
    w = center_q(yS_sparse, q)
    e0_rec = []
    for i in range(n):
        w_blk = [int(w[0, i * k + j]) for j in range(k)]
        num = w_blk[k - 1] + sum((q >> (j + 1)) * w_blk[j] for j in range(k - 1))
        assert num % q == 0
        e0_rec.append(num // q)
    # Cross-check exact agreement with rational S^{-1}
    w_Q = vector(QQ, [int(x) for x in w.flat])
    e_hat_Q = w_Q * S_inv
    assert all(x in ZZ for x in e_hat_Q)
    e_hat = np.array([[int(x) for x in e_hat_Q]], dtype=object)
    assert all(e0_rec[i] == int(e_hat[0, i * k]) for i in range(n))
    s_hat = np.array([[(int(y[0, i * k]) - e0_rec[i]) % q for i in range(n)]], dtype=object)
    assert np.array_equal(s_hat, s)
    # Direct ciphertext decryption: c2 = s^T p + e2 + mu * floor(q/2)
    p_vec = rng.integers(0, q, size=(n, 4), dtype=np.int64).astype(object)
    mu = rng.integers(0, 2, size=(1, 4), dtype=np.int64).astype(object)
    e2 = rng.integers(-2, 3, size=(1, 4), dtype=np.int64).astype(object)
    c2 = np.mod(s @ p_vec + e2 + mu * (q // 2), q)
    dec_raw = center_q(c2 - s_hat @ p_vec, q)
    mu_hat = np.array([[1 if abs(int(x)) > q // 4 else 0 for x in dec_raw.flat]], dtype=object)
    assert np.array_equal(mu_hat, mu)
    # Part 2 (Theorem 4.4): Decision LWE distinguisher using O(nk) sparse S-mult & integer divisibility check
    T_noise = 1
    assert 2 * T_noise + 1 <= math.sqrt(q) / 2.0
    def decide_lwe(v_cand):
        yc = np.mod(-(v_cand @ Z_FC), q)
        wc = center_q(mul_S_sparse(yc, n, k, q), q)
        sh_list = []
        for i in range(n):
            wb = [int(wc[0, i * k + j]) for j in range(k)]
            num = wb[k - 1] + sum((q >> (j + 1)) * wb[j] for j in range(k - 1))
            if num % q != 0:
                return False
            sh_list.append((int(yc[0, i * k]) - (num // q)) % q)
        sh = np.array([sh_list], dtype=object)
        resid = center_q(v_cand - sh @ B, q)
        return maxabs_np(resid) <= T_noise
    assert decide_lwe(v) is True
    fp_cnt = 0
    for _ in range(200):
        u_cand = rng.integers(0, q, size=(1, K_cols), dtype=np.int64).astype(object)
        if decide_lwe(u_cand):
            fp_cnt += 1
    assert fp_cnt == 0, f"Unexpected false positive on uniform sample for q={q}: {fp_cnt}"
print("[PASS] 3. Direct O(Knk)+O(nk) sparse-S Search & Decision LWE recovery + decryption (prime, odd-comp, smooth, pow2)")

# 3b. Theorem 4.4 Part 2 small-modulus T=0 boundary (q in {2, 3}, delta_0 = q^{n-K} <= 2^{-K/2})
for q_sm in [2, 3]:
    q_sm = int(q_sm)
    n_sm, k_sm = int(3), int(ceil_log(q_sm))
    m_sm = int(n_sm * k_sm)
    K_sm = int(max(2 * n_sm, 40))
    G_sm = gadget_i64(n_sm, m_sm, q_sm).astype(object)
    Z_sm = rng.integers(-1, 2, size=(K_sm, m_sm), dtype=np.int64).astype(object)
    Z_sm[:m_sm, :] = -np.eye(m_sm, dtype=object)
    B_sm_r = rng.integers(0, q_sm, size=(n_sm, K_sm - m_sm), dtype=np.int64).astype(object)
    B_sm_l = np.mod(G_sm + B_sm_r @ Z_sm[m_sm:, :], q_sm)
    B_sm = np.hstack([B_sm_l, B_sm_r])
    assert np.array_equal(np.mod(B_sm @ Z_sm, q_sm), np.mod(-G_sm, q_sm))
    s_sm = rng.integers(0, q_sm, size=(1, n_sm), dtype=np.int64).astype(object)
    v_sm = np.mod(s_sm @ B_sm, q_sm)  # T = 0 (exact noiseless boundary)
    def decide_t0(v_cand):
        yc = np.mod(-(v_cand @ Z_sm), q_sm)
        wc = center_q(mul_S_sparse(yc, n_sm, k_sm, q_sm), q_sm)
        sh_list = []
        for i in range(n_sm):
            wb = [int(wc[0, i * k_sm + j]) for j in range(k_sm)]
            num = wb[k_sm - 1] + sum((q_sm >> (j + 1)) * wb[j] for j in range(k_sm - 1))
            if num % q_sm != 0:
                return False, None
            sh_list.append((int(yc[0, i * k_sm]) - (num // q_sm)) % q_sm)
        sh = np.array([sh_list], dtype=object)
        return maxabs_np(center_q(v_cand - sh @ B_sm, q_sm)) == 0, sh
    ok_sm, sh_sm = decide_t0(v_sm)
    assert ok_sm and np.array_equal(sh_sm, s_sm)
    fp_sm = sum(1 for _ in range(200) if decide_t0(rng.integers(0, q_sm, size=(1, K_sm), dtype=np.int64).astype(object))[0])
    assert fp_sm == 0, f"Unexpected T=0 false positive at q={q_sm}: {fp_sm}"
print("[PASS] 3b. Theorem 4.4 Part 2 T=0 boundary (q in {2, 3}, delta_0 = q^{n-K} <= 2^{-K/2}, 0/200 false positives)")

# 4. L=1 equivalence to plain SIS/LWE (prime & composite CRT GL_m(Z_q) formula)
for (m, q) in [(4, 7), (4, 15), (5, 21), (4, 9), (4, 8), (5, 30)]:
    m, q = int(m), int(q)
    theo = 1.0
    for p, _ in factor(q):
        p = int(p)
        for i in range(1, m + 1):
            theo *= (1.0 - p ** (-i))
    trials = 1000
    inv_cnt = 0
    for _ in range(trials):
        R = matrix(ZZ, rng.integers(0, q, size=(m, m)).tolist())
        if math.gcd(int(R.det()), q) == 1:
            inv_cnt += 1
    assert abs(inv_cnt / trials - theo) < 0.05
    # Verify exact algebraic bijection A = W*R + G <=> W = (A - G)*R^{-1} mod q
    n = int(1)
    G = gadget_i64(n, m, q)
    while True:
        R_z = rng.integers(0, q, size=(m, m), dtype=np.int64)
        Rm = matrix(Zmod(q), R_z.tolist())
        if math.gcd(int(matrix(ZZ, R_z.tolist()).det()), q) == 1:
            R_inv = Rm.inverse()
            break
    A = matrix(Zmod(q), rng.integers(0, q, size=(n, m)).tolist())
    Gm = matrix(Zmod(q), G.tolist())
    W = (A - Gm) * R_inv
    assert W * Rm + Gm == A
    # Also verify 1-Succinct SIS/LWE == Plain SIS/LWE trapdoor simulation (small T, no GL condition).
    # Construct trapdoored W = W_bar * [-R_w; I_{nk}] + [0 | G_tight] so W * [I; R_w] = G_tight (mod q)
    k = int(ceil_log(q))
    m_suc = max(m, 2 * n * k)
    A_plain = rng.integers(0, q, size=(n, m_suc), dtype=np.int64).astype(object)
    G_t = gadget_i64(n, n * k, q).astype(object)
    W_left = rng.integers(0, q, size=(n, m_suc - n * k), dtype=np.int64).astype(object)
    # Binary R_w in {0,1} ensures 2-universal LHL uniformity over arbitrary composite q >= 2;
    # its largest singular value satisfies s_1(R_w) <= ||R_w||_F <= sqrt(nk*(k_W - nk)) <= k_W/2 (Thm. 5.7 Pt. 1).
    R_w = rng.integers(0, 2, size=(m_suc - n * k, n * k), dtype=np.int64).astype(object)
    s1_Rw = float(np.linalg.svd(R_w.astype(float), compute_uv=False)[0])
    assert s1_Rw <= math.sqrt((m_suc - n * k) * (n * k)) + 1e-9 and s1_Rw <= m_suc / 2.0 + 1e-9
    W_right = np.mod(G_t - W_left @ R_w, q)
    W_suc = np.hstack([W_left, W_right])
    T_W = np.vstack([R_w, np.eye(n * k, dtype=object)])  # W_suc * T_W == G_tight (mod q)
    # Randomize with short T_1 in {-1,0,1}^{m_suc x nk}: [A_plain | W_suc] * [T_1; T_W * G^{-1}(G_t - A_plain*T_1)] == G_tight.
    T_1 = rng.integers(-1, 2, size=(m_suc, n * k), dtype=np.int64).astype(object)
    target_rem = np.mod(G_t - A_plain @ T_1, q)
    T_2 = T_W @ Ginv_pad_np(target_rem.astype(np.int64), n * k, q).astype(object)
    T_full = np.vstack([T_1, T_2])
    assert np.array_equal(np.mod(np.hstack([A_plain, W_suc]) @ T_full, q), np.mod(G_t, q))
print("[PASS] 4. L=1 boundary: CRT GL_m(Z_q) bijection & 1-Succinct [A|W] binary-R_W simulation (all q)")
