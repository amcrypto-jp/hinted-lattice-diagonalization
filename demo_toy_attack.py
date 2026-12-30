"""
A short, self-contained walkthrough of the attack on one small instance.

Run:   python3 demo_toy_attack.py
       (plain Python + NumPy; no SageMath import is required)

What it does, in five steps:
  1. Builds a decomposed SIS instance (n=1, m=2, q=3, L=2m^2=8) with uniform R.
  2. Runs direct column-wise bilinear diagonalization over Z and checks
     B * Z_{F,C} = -G_tight (mod q) with exact integer arithmetic.
  3. Builds the kernel K, checks B * K = 0 (mod q), and reports its row rank
     over Q (certified by exact Gaussian elimination modulo large primes; the
     full rational-rank identity also follows from |det(S)| = q^n).
  4. Recovers an LWE secret from a noiseless sample with the closed-form
     integer procedure, explaining why the small trapdoor cannot fit a
     nonzero error at q=3.
  5. Walks through the paper's composite-modulus Example 4.5 (q=15,
     nonzero e_tilde = (1, -1, 0, 1)) in full integers.

Openings Z and kernels K are held in Python arbitrary-precision integers and
are never reduced modulo q. This is a demonstration, not a test suite; the
full checks live in run_all.sh.
"""
import numpy as np

from core_lattice import ceil_log, build_gadget_kernel_S, DecomposedCommit, Ginv_pad_batch_i64
from verify_direct_attack import DirectBilinearAttack


def banner(text):
    print("\n" + "=" * 74)
    print(text)
    print("=" * 74)


def _row_rank_over_Q(A):
    """Full row rank over Q, certified by exact Gaussian elimination mod p.

    If a minor is nonzero mod p it is nonzero over Z, so
    rank_Q(A) >= rank_{F_p}(A). When rank_{F_p}(A) equals the row count,
    A therefore has full row rank over Q. (Cross-multiplication without
    division would be exponentially slow here and is deliberately avoided.)
    """
    import numpy as _np

    nrows = len(A)
    ncols = len(A[0])
    rank = 0
    for p in (1_000_000_007, 998_244_353):
        Amod = _np.array([[int(v) % p for v in row] for row in A], dtype=_np.int64)
        rank = 0
        for col in range(ncols):
            piv = -1
            for r in range(rank, nrows):
                if Amod[r, col] % p != 0:
                    piv = r
                    break
            if piv < 0:
                continue
            if piv != rank:
                Amod[[rank, piv]] = Amod[[piv, rank]]
            pv = int(Amod[rank, col]) % p
            inv = pow(pv, p - 2, p)
            Amod[rank] = (Amod[rank] * inv) % p
            for r in range(nrows):
                if r != rank and Amod[r, col] % p != 0:
                    Amod[r] = (Amod[r] - Amod[r, col] * Amod[rank]) % p
            rank += 1
            if rank == nrows:
                break
        if rank == nrows:
            return rank
    return rank


def _example_q15():
    """Step 4b: the paper's composite-modulus Example 4.5, recomputed exactly."""
    q, k = 15, 4
    print("\n--- Step 4b: Composite-modulus Example 4.5 (q=15, nonzero e_tilde) ---")
    print("q=15, k=4, g^T=(1,2,4,8); S_1 last column = (1,1,1,1)^T")
    S1 = build_gadget_kernel_S(1, k, q)
    s, e_tilde = 11, np.array([[1, -1, 0, 1]], dtype=object)
    g = np.array([[1, 2, 4, 8]], dtype=object)
    y = (s * g + e_tilde) % q
    print(f"s={s}, e_tilde={e_tilde[0].tolist()}, projected y={y[0].tolist()}")
    yS_mod = (y @ S1) % q
    center = np.vectorize(lambda x: int(x) - q if int(x) > q // 2 else int(x))
    w = center(yS_mod)
    print(f"y*S_1 mod q = {yS_mod[0].tolist()}, centered w = {w[0].tolist()}")
    assert np.array_equal(w, e_tilde @ S1), "centering failed to recover e_tilde*S_1"
    N0 = int(w[0, k - 1]) + sum((q >> (j + 1)) * int(w[0, j]) for j in range(k - 1))
    print(f"N_0 = w_3 + 7*w_0 + 3*w_1 + 1*w_2 = {N0} = {q} * ({N0 // q})")
    e0 = N0 // q
    s_hat = (int(y[0, 0]) - e0) % q
    print(f"e_0={e0}, s_hat = (y_0 - e_0) mod q = {s_hat}")
    assert N0 % q == 0 and s_hat == s
    print("Example 4.5 check: True (q=15 composite; no rational inversion used)")


def main():
    # --- Parameters -------------------------------------------------------
    n, m, q, L, r_arity = 1, 2, 3, 8, 2
    k = ceil_log(q)
    mg = n * k
    K = L * L * m
    print(f"Decomposed SIS instance: n={n}, m={m}, q={q}, L={L}, K=L^2*m={K}, k={k}")

    o = DecomposedCommit(n=n, m=m, q=q, L=L, R_mode="uniform", seed=7)
    print(f"uniform R mod q; active rows K_act = {o.K_act}")

    # --- 1-2. Diagonalization ---------------------------------------------
    atk = DirectBilinearAttack(o, r_arity=r_arity, bp_mode="mod_acc")
    Z_FC, ell_used = atk.recover_full_gadget_trapdoor(strict_diagnostics=False)
    zmax = int(max(abs(int(v)) for v in Z_FC.flat))
    print(f"||Z_{{F,C}}||_inf = {zmax}  (exact, over Z; never reduced mod q)")
    Gt = o.G_tight
    residual = (o.B @ Z_FC + Gt) % q
    assert not residual.any(), "trapdoor relation failed"
    print(f"B * Z_{{F,C}} == -G_tight (mod {q}): True")
    print(f"ell = {ell_used}, K_rows = {o.K_rows}")

    # --- 3. Kernel --------------------------------------------------------
    S = build_gadget_kernel_S(n, mg, q)
    Ginv_B = Ginv_pad_batch_i64(o.B[None, :, :], mg, q)[0]
    Kmat = np.concatenate(
        [np.eye(o.K_rows, dtype=object) + Z_FC @ Ginv_B, -(Z_FC @ S)], axis=1
    )
    BK = (o.B @ Kmat) % q
    assert not BK.any(), "B * K != 0 (mod q)"
    rk = _row_rank_over_Q(Kmat)
    # |det(S_1)| = q (Lemma 2.2); S is block-diagonal with an identity tail.
    detS = q ** n
    print(f"B * K == 0 (mod {q}): True")
    print(f"rank_Q(K) = {rk} of {o.K_rows} rows (certified by exact elimination mod p;")
    print(f"  consistent with |det(S)| = q^n = {detS}, the full-rank argument of Theorem 3.6)")
    assert rk == o.K_rows, "kernel K is not full row rank"

    # --- 4. LWE secret recovery (noiseless toy sample) --------------------
    print("\n--- Step 4: LWE recovery on the q=3 toy instance (noiseless sample) ---")
    print(
        "Note: ||Z_{F,C}||_inf >> q=3 here, so Theorem 4.4's condition "
        "||e^T Z_{F,C}||_inf < q/(2(k+1)) fails for any nonzero error. "
        "We therefore use e=0 on this tiny instance; Step 4b below "
        "recomputes the paper's q=15 example with nonzero error."
    )
    s = np.array([[2]], dtype=object)
    e = np.zeros((1, o.K_rows), dtype=object)
    v = (s @ o.B + e) % q
    print(f"LWE sample v = s*B + e, s = {int(s[0, 0])}, e = 0")

    y = (-(v @ Z_FC)) % q
    yS = (y @ S) % q
    center = np.vectorize(lambda x: int(x) - q if int(x) > q // 2 else int(x))
    w = center(yS)
    N0 = int(w[0, k - 1]) + sum((q >> (j + 1)) * int(w[0, j]) for j in range(k - 1))
    e0 = N0 // q
    s_hat = (int(y[0, 0]) - e0) % q
    print(f"projected y = {y.tolist()}")
    print(f"centered y*S = {w.tolist()}")
    print(f"N_0 = {N0} = {q} * ({e0})")
    print(f"secret s = {int(s[0, 0])}, recovered s_hat = {s_hat}")
    assert s_hat == int(s[0, 0])

    _example_q15()

    banner("All steps completed: trapdoor, kernel, and secret recovery agree.")


if __name__ == "__main__":
    banner("Toy decomposed-SIS / LWE walkthrough (q = 3, exact integer arithmetic)")
    main()
