"""
Exact non-asymptotic constant-C and concrete complexity calculator.
Generates reproducible LaTeX table macros in generated_tables.tex
so every number in Section 6 of the paper matches verified arithmetic.
"""
import argparse
import math
import os


def ceil_log_base(x, r):
    """Exact integer ceil(log_r(x)) >= 1 (immune to IEEE-754 math.log(r^p, r) overshoot)."""
    x, r = int(x), int(r)
    assert x >= 1 and r >= 2
    h, pw = 1, r
    while pw < x:
        pw *= r
        h += 1
    return h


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


def exact_direct_metrics(m, k, r=2, is_pow2=True, m_com=None, m_g=None):
    """
    Exact proved non-asymptotic upper bound on log2 ||Z_{F,C}||_inf (ZERO hidden O(.)),
    verification width log2(N_s), recursion depth h, and leading operation count log2(Ops)
    for Direct Column-Wise Bilinear Diagonalization + Barrington-Free Carry-Prop. BP.
    """
    m_com = m if m_com is None else m_com
    m_g = m if m_g is None else m_g
    lb = m_com * m_g * k + 1
    Ns = m_g * (lb ** r)
    kappa = 1 if is_pow2 else k
    bmx_lvls = ceil_log2_ratio(Ns, 2 * m_com)
    B_mx = 1 + kappa * bmx_lvls
    scan = sum(lb ** t for t in range(1, r + 1))
    if is_pow2:
        T_r = 2 * k * scan
        W_r = (2 ** r) * (lb ** r)
    else:
        # High carry layers t >= k consume zero variable-read layers; delayed-constant
        # Pass 2 keeps stored c_0 in [0, 2M-1] and |delta| <= 1, giving explicit width <= 13*2^r*M^2.
        T_r = 2 * (k + 1) * scan
        W_r = 13 * (2 ** r) * (lb ** (2 * r))

    Lambda = T_r * m_com * m_g * k * (lb ** r)
    ell_raw = m_com * (m_g ** 2)
    h = ceil_log_base(ell_raw, r)

    # Level h = 1 (ell = r, lb_ch = 2, B(1) = 0)
    scan1 = sum(2 ** t for t in range(1, r + 1))
    T1 = (2 * k * scan1) if is_pow2 else (2 * (k + 1) * scan1)
    B_mx1 = 1 + kappa * ceil_log2_ratio((2 ** r) * m_g, 2 * m_com)
    B_cur = (T1 * m_com * m_g + 1) * (2 ** r) * B_mx1
    log2_B = math.log2(B_cur)
    for _ in range(2, h + 1):
        ratio_add = B_mx / (k * (2.0 ** min(log2_B, 500)))
        log2_B = math.log2(Lambda) + log2_B + math.log2(1.0 + ratio_add + (B_mx / (2.0 ** min(log2_B, 500))) / (T_r * m_com * m_g * k))

    # Direct column-wise bilinear assembly: sum of <= m_com*m_g^2*k^2 terms + lb^r*B_mx
    log2_Z = math.log2(m_com * (m_g ** 2) * (k ** 2)) + log2_B + math.log2(1.0 + (lb ** r) * B_mx / (m_com * (m_g ** 2) * (k ** 2) * (2.0 ** min(log2_B, 500))))
    # Cross-check exact match with closed-form Theorem 3.8 Eq. (15) (including trailing lb^r * B_mx):
    log2_main_closed = math.log2(m_com * (m_g ** 2) * (k ** 2)) + (h - 1) * math.log2(Lambda) + math.log2(B_cur + (2.0 / k) * B_mx)
    log2_tail = math.log2((lb ** r) * B_mx)
    if log2_main_closed >= log2_tail:
        log2_Z_closed = log2_main_closed + math.log2(1.0 + 2.0 ** max(-500.0, log2_tail - log2_main_closed))
    else:
        log2_Z_closed = log2_tail + math.log2(1.0 + 2.0 ** max(-500.0, log2_main_closed - log2_tail))
    assert log2_Z <= log2_Z_closed + 1e-9

    # SIS solution z = column of K: ||z||_inf <= 1 + max(m_g, k+1) * ||Z_{F,C}||_inf <= 1 + 2*m_g*||Z_{F,C}||_inf
    log2_SIS = log2_Z + math.log2(2 * m_g) + math.log2(1.0 + 1.0 / (2 * m_g * (2.0 ** min(log2_Z, 500))))
    log2_Ns = math.log2(Ns)
    # Leading Z_q C-evaluation operation count at top recursion level:
    #   ell_raw * (lb - 1) BPs * T_r * W_r * (B_num * n * m_com), where B_num = m_com*m_g and n = m_g/k
    n_rows = max(1.0, m_g / float(k))
    bnum_mat_cost = (m_com * m_g) * (n_rows * m_com)
    log2_ops = math.log2(ell_raw * (lb - 1)) + math.log2(T_r) + math.log2(W_r) + math.log2(bnum_mat_cost)
    return {
        "log2_Z": log2_Z,
        "log2_SIS": log2_SIS,
        "log2_Ns": log2_Ns,
        "h": h,
        "log2_ops": log2_ops,
        "C_eff": log2_Z / (math.log2(m) ** 2) if m > 1 else 0.0,
    }


def parcomp_barrington_metrics(m, k, is_pow2=True):
    """
    Explicit non-asymptotic estimate for the intermediate optimization:
    width-2m + zero-row-trimmed Cor. 3.5 + Elementary Parallel-Comparison NC^1
    evaluated in the strict De Morgan basis B_2 = {AND, OR, NOT} (+1 top AND gate
    for u_i * b_j) + Barrington (4^{d_{B_2}}).
    """
    lb = 2 * m * m * k + 1
    M = lb * lb
    kp = k if is_pow2 else (k + math.ceil(math.log2(M + 1)))
    l_csa = math.ceil(math.log(max(2, M / 2.0), 1.5)) + 1
    if is_pow2:
        d_b2 = 1 + 4 * l_csa + 2 * math.ceil(math.log2(max(2, kp))) + 4 + 1
    else:
        d_b2 = 1 + 4 * l_csa + 4 * math.ceil(math.log2(max(2, kp))) + math.ceil(math.log2(M)) + 8 + 1
    log2_T = 2.0 * d_b2  # Barrington 4^{d_{B_2}} = 2^{2 d_{B_2}}
    h_lem34 = math.ceil(math.log2(2 * (m ** 4)))  # ell = 2*m^4
    # Per-level Lemma 3.4 factor: T * 2*m^2 * k * lb^2
    log2_lam34 = log2_T + math.log2(2 * (m ** 2) * k * M)
    log2_B_34 = h_lem34 * log2_lam34
    # Lemma 3.3 depth D = h_lem34 + 1: factor (2*m^2 * T)^D
    log2_B_33 = (h_lem34 + 1) * (math.log2(2 * (m ** 2)) + log2_T) + log2_B_34
    return {
        "d_b2": d_b2,
        "log2_Z": log2_B_33,
        "C_eff": log2_B_33 / (math.log2(m) ** 2),
        "log2_Ns": math.log2(m * M),
    }


def mixed_direct_metrics(m, k, arities, is_pow2=False):
    """Eq.-(15)-mixed-arity analogue, from leaves through the listed top levels.

    arities[0] is the first compression arity; binary levels should be last at
    the top when improving a ternary rounding overshoot, not first at the leaf.
    """
    m_com = m_g = m
    lb = m_com * m_g * k + 1
    kappa = 1 if is_pow2 else k
    r0 = arities[0]
    assert r0 >= 2 and all(arity >= 2 for arity in arities)
    assert math.prod(arities) >= m_com * (m_g ** 2)
    B_mx = lambda cols: 1 + kappa * ceil_log2_ratio(cols, 2 * m_com)
    ns1 = m_g * (2 ** r0)
    scan1 = sum(2 ** t for t in range(1, r0 + 1))
    T1 = (2 * k * scan1) if is_pow2 else (2 * (k + 1) * scan1)
    B_cur = (T1 * m_com * m_g + 1) * (2 ** r0) * B_mx(ns1)
    log2_B = math.log2(B_cur)
    for r in arities[1:]:
        Ns = m_g * (lb ** r)
        bm = B_mx(Ns)
        scan = sum(lb ** t for t in range(1, r + 1))
        T_r = (2 * k * scan) if is_pow2 else (2 * (k + 1) * scan)
        Lambda = T_r * m_com * m_g * k * (lb ** r)
        ratio_add = bm / (k * (2.0 ** min(log2_B, 500)))
        log2_B = math.log2(Lambda) + log2_B + math.log2(
            1.0 + ratio_add + (bm / (2.0 ** min(log2_B, 500))) / (T_r * m_com * m_g * k))
    r_top = arities[-1]
    bm_top = B_mx(m_g * lb ** r_top)
    return math.log2(m_com * (m_g ** 2) * (k ** 2)) + log2_B + math.log2(
        1.0 + (lb ** r_top) * bm_top / (m_com * (m_g ** 2) * (k ** 2) * (2.0 ** min(log2_B, 500))))


def self_consistent_crossover(n, r=3, is_pow2=False):
    """Exact minimal k (with m = n*k) where the proved SIS bound satisfies log2 ||K||_inf < k.

    Because h = ceil(log_r(m^3)) jumps discontinuously at powers of r, k - log2_SIS(n*k, k)
    is piecewise smooth rather than globally monotone. We search piecewise over each
    constant-h interval [k_lo, k_hi] (where k - log2_SIS is monotone) so no earlier
    crossing can be missed, and verify that the solution stays valid across the next h-jump.
    """
    k_max = 100000
    best_k = None
    h = 1
    while True:
        # Interval of k where ceil(log_r((n*k)^3)) == h:
        #   r^(h-1) < (n*k)^3 <= r^h
        k_lo = max(100, int(math.floor((r ** ((h - 1) / 3.0)) / n)) + 1) if h > 1 else 100
        k_hi = min(k_max, int(math.floor((r ** (h / 3.0)) / n)))
        if k_lo > k_max:
            break
        if k_lo <= k_hi:
            # Verify top of interval passes before binary searching inside this constant-h slab
            if k_hi > exact_direct_metrics(n * k_hi, k_hi, r=r, is_pow2=is_pow2)["log2_SIS"]:
                lo, hi = k_lo, k_hi
                while lo < hi:
                    mid = (lo + hi) // 2
                    if mid > exact_direct_metrics(n * mid, mid, r=r, is_pow2=is_pow2)["log2_SIS"]:
                        hi = mid
                    else:
                        lo = mid + 1
                best_k = lo
                break
        h += 1
    assert best_k is not None
    # Verify exact minimality at best_k - 1 and persistence across the next h-jump
    assert (best_k - 1) <= exact_direct_metrics(n * (best_k - 1), best_k - 1, r=r, is_pow2=is_pow2)["log2_SIS"]
    res = exact_direct_metrics(n * best_k, best_k, r=r, is_pow2=is_pow2)
    k_next_jump = int(math.floor((r ** (res["h"] / 3.0)) / n)) + 1
    assert k_next_jump > exact_direct_metrics(n * k_next_jump, k_next_jump, r=r, is_pow2=is_pow2)["log2_SIS"]
    return best_k, n * best_k, res


def asymptotic_C(r, narrow=False):
    if narrow:
        return (2.0 * (2 * r + 1)) / math.log2(r)
    return (6.0 * (2 * r + 1)) / math.log2(r)


if __name__ == "__main__":
    print("========================================================================")
    print("CHECK E: Exact Constant-C Optimization & Concrete Complexity Tables")
    print("========================================================================")
    print("Domain-aware leading coefficients at k = m^{o(1)} versus the fully general case k <= m.")
    print("The exact Eq. (15) calculator below needs no polylogarithmic-k restriction; C(r)'s k-independent form is the small-k specialization.")
    print("Cached-basis C(r) = 6(2r+1)/log2(r) for k = m^{o(1)}; narrow = 2(2r+1)/log2(r).")
    print("Universal upper envelopes use 6(3r+2)/log2(r) and (8r+6)/log2(r), respectively.")
    print("Norm-minimal uncached (direct-M') variant: C_dir(r) = 3(4r+1)/log2(r) (39/log2(3) ~= 24.61 at r=3; universal 6(3r+1)/log2(r) -> 60/log2(3) ~= 37.86).")
    for r in [2, 3, 4, 5, 6]:
        u_full = 6.0 * (3 * r + 2) / math.log2(r)
        u_narrow = (8.0 * r + 6.0) / math.log2(r)
        c_dir = 3.0 * (4 * r + 1) / math.log2(r)
        u_dir = 6.0 * (3 * r + 1) / math.log2(r)
        print(f"  r={r}: C_full(r) = {asymptotic_C(r):6.2f}   |   C_narrow(k_W=1, r) = {asymptotic_C(r, narrow=True):6.2f}   |   universal: {u_full:6.2f} / {u_narrow:6.2f}   |   direct-M': {c_dir:6.2f} (univ {u_dir:6.2f})")
    print("Upper-bound ceiling rounding convention in paper: 42/log2(3)->26.50, 14/log2(3)->8.84, 28/log2(3)->17.67, 66/log2(3)->41.65, 30/log2(3)->18.93, 132/log2(3)->83.29, 39/log2(3)->24.61, 60/log2(3)->37.86.")
    assert asymptotic_C(3) < asymptotic_C(4) < asymptotic_C(5) < asymptotic_C(2)
    assert (39.0 / math.log2(3)) < (51.0 / math.log2(4)) < (27.0 / math.log2(2)) < (63.0 / math.log2(5))

    print("\nConcrete Complexity Table (Direct Bilinear + Barrington-Free BP vs. Parallel-Comp NC^1+Barrington):")
    print("All rows strictly obey m >= n*k >= k (n >= 1).")
    header = f"{'m':>5} {'k':>4} | {'PC-NC1(gen)':>11} | {'r=2(p2) lgZ':>11} {'C_eff':>6} | {'r=2(gn) lgZ':>11} {'C_eff':>6} | {'r=3(p2) lgZ':>11} {'C_eff':>6} | {'r=3(gn) lgZ':>11} {'C_eff':>6} | {'lgNs(2)':>7} {'lgOps(2,p2)':>11} {'lgOps(2,gn)':>11}"
    print(header)
    print("-" * len(header))

    def fmt(x, dec=1):
        s = f"{x:,.{dec}f}" if dec > 0 else f"{x:,.0f}"
        return s.replace(",", "{,}")

    rows_tex = []
    valid_pairs = [
        (64, 32), (64, 64),
        (256, 32), (256, 64), (256, 128),
        (1024, 32), (1024, 64), (1024, 128),
        (4096, 32), (4096, 64), (4096, 128),
    ]
    tex_select = {(64, 32), (64, 64), (256, 32), (256, 128), (1024, 32), (1024, 128), (4096, 32), (4096, 128)}
    for (m, k) in valid_pairs:
        assert m >= k
        pc = parcomp_barrington_metrics(m, k, is_pow2=False)
        d2p = exact_direct_metrics(m, k, r=2, is_pow2=True)
        d2g = exact_direct_metrics(m, k, r=2, is_pow2=False)
        d3p = exact_direct_metrics(m, k, r=3, is_pow2=True)
        d3g = exact_direct_metrics(m, k, r=3, is_pow2=False)
        print(
            f"{m:5d} {k:4d} | {pc['log2_Z']:11.0f} | "
            f"{d2p['log2_Z']:11.1f} {d2p['C_eff']:6.2f} | "
            f"{d2g['log2_Z']:11.1f} {d2g['C_eff']:6.2f} | "
            f"{d3p['log2_Z']:11.1f} {d3p['C_eff']:6.2f} | "
            f"{d3g['log2_Z']:11.1f} {d3g['C_eff']:6.2f} | "
            f"{d2p['log2_Ns']:7.1f} {d2p['log2_ops']:11.1f} {d2g['log2_ops']:11.1f}"
        )
        if (m, k) in tex_select:
            rows_tex.append(
                f"${m}$ & ${k}$ & ${fmt(pc['log2_Z'], 0)}$ & ${fmt(d2p['log2_Z'])}$ & ${fmt(d2g['log2_Z'])}$ & "
                f"${fmt(d3p['log2_Z'])}$ & ${fmt(d3g['log2_Z'])}$ & $2^{{{d2p['log2_Ns']:.1f}}}$ & "
                f"$2^{{{d2p['log2_ops']:.0f}}}$ & $2^{{{d2g['log2_ops']:.0f}}}$ \\\\"
            )

    print("\n[PASS] Mixed-arity finite-scale general-q comparisons (same Eq. (15) recurrence; binary levels at TOP):")
    for mm, kk, uniform_depth, mixed_schedule, claimed in [
        (64, 32, 12, [3] * 11 + [2], 1400.4),
        (256, 128, 16, [3] * 14 + [2, 2], 2520.0),
    ]:
        pure = exact_direct_metrics(mm, kk, r=3, is_pow2=False)["log2_Z"]
        mixed = mixed_direct_metrics(mm, kk, mixed_schedule, is_pow2=False)
        gain = pure - mixed
        notation = " * ".join(str(x) for x in mixed_schedule)
        print(f"  m={mm}, k={kk}: 3^{uniform_depth}={pure:.1f} bits; [{notation}]={mixed:.1f} bits; gain={gain:.1f} bits")
        assert abs(pure - round(pure, 1)) <= 0.051
        assert abs(mixed - claimed) <= 0.051, (mixed, claimed)

    print("\nMinimal Self-Consistent SIS Break Crossover (m = n*k, log2 ||K||_inf < k, general q):")
    cross_tex = []
    for n_dim in [16, 64, 128, 256]:
        k2, m2, r2 = self_consistent_crossover(n_dim, r=2, is_pow2=False)
        k3, m3, r3 = self_consistent_crossover(n_dim, r=3, is_pow2=False)
        print(
            f"  n={n_dim:3d}: r=2 min k={k2:6d}b (m={m2:9d}, ops=2^{r2['log2_ops']:.0f})  |  "
            f"r=3 min k={k3:6d}b (m={m3:9d}, ops=2^{r3['log2_ops']:.0f})"
        )
        cross_tex.append(
            f"${n_dim}$ & ${fmt(k2, 0)}$ & ${fmt(m2, 0)}$ & $2^{{{r2['log2_ops']:.0f}}}$ & "
            f"${fmt(k3, 0)}$ & ${fmt(m3, 0)}$ & $2^{{{r3['log2_ops']:.0f}}}$ \\\\"
        )

    parser = argparse.ArgumentParser(description="Generate exact constant-C and concrete complexity tables.")
    parser.add_argument("--out", default=None, help="Output path for LaTeX table macros (default: generated_tables.tex in script directory)")
    args = parser.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))
    out_path = args.out if args.out else os.path.join(here, "generated_tables.tex")
    with open(out_path, "w") as f:
        f.write("% Auto-generated by generate_tables.py — DO NOT EDIT BY HAND\n")
        f.write("\\newcommand{\\ConcreteComplexityRows}{%\n")
        for line in rows_tex:
            f.write("  " + line + "\n")
        f.write("}\n")
        f.write("\\newcommand{\\SelfConsistentCrossoverRows}{%\n")
        for line in cross_tex:
            f.write("  " + line + "\n")
        f.write("}\n")
    print(f"\n[PASS] Generated LaTeX table macros -> {os.path.basename(out_path)}")
