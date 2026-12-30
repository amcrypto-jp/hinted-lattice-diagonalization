/-
  HintedLattice/DeltaCompression.lean

  Formal machine-checked proofs (pure Lean 4 Core, no external dependencies) of
  Theorem 4.3 (Pass-Through Delta-Compression & Base-b Block-Count Reduction):

    Proves the two-case support-interval bound over Nat for every commitment
    width m >= 1, every step size 1 <= Delta <= m (L_base = m + Delta), and
    every column count N >= 1:
      1. Two-case interval-length step:
           lambda_{t+1} * L_base <= m * lambda_t + 2 * m * L_base;
      2. Inductive invariant across all rounds t:
           lambda_t * Delta <= 2 * m * L_base;
      3. Touched-chunks bound in every round t:
           c_t <= (2 * m) / Delta + 2;
      4. Width contraction for every W >= L_base:
           (W' - (L_base - 1)) * L_base <= m * (W - (L_base - 1)).
-/

namespace HintedLattice.DeltaCompression

/-- Given a contiguous support interval `[a, b]` of length `lam = b - a + 1` inside a
    matrix of width `W = ng * L_base + rem` (`rem < L_base`), computes the number `c_t`
    of compressed chunks (out of `0 .. ng - 1`) that intersect `[a, b]`, and the number
    `x_rem` of rows of `[a, b]` lying in the untouched remainder `[ng * L_base, W - 1]`. -/
def intervalStep (m Delta : Nat) (ng : Nat) (a b : Nat) : Nat × Nat :=
  let L_base := m + Delta
  let first_g := a / L_base
  let last_g := Nat.min (ng - 1) (b / L_base)
  let c_t := if first_g < ng ∧ ng > 0 then last_g + 1 - first_g else 0
  let x_rem := if b ≥ ng * L_base then b + 1 - Nat.max a (ng * L_base) else 0
  (c_t, x_rem)

/-- **Theorem 4.3 (Key Two-Case Interval-Length Recurrence):**
    For any `m >= 1`, `1 <= Delta <= m` (`L_base = m + Delta`), any `ng >= 0`, `rem < L_base`,
    and any valid contiguous interval `a <= b < ng * L_base + rem` of length `lam = b - a + 1`,
    let `(c_t, x_rem) := intervalStep m Delta ng a b` and `lam' := c_t * m + x_rem`. Then:
      - If `c_t = 0`, `lam' = lam`;
      - If `c_t >= 1`, `lam' * L_base <= m * lam + 2 * m * L_base`! -/
theorem interval_length_step
    (m Delta ng rem a b : Nat)
    (hm : m ≥ 1) (hD1 : Delta ≥ 1) (hD2 : Delta ≤ m)
    (hrem : rem < m + Delta) (hab : a ≤ b) (hb : b < ng * (m + Delta) + rem) :
    let L := m + Delta
    let lam := b + 1 - a
    let (c_t, x_rem) := intervalStep m Delta ng a b
    let lam' := c_t * m + x_rem
    (c_t = 0 → lam' = lam) ∧
    (c_t ≥ 1 → lam' * L ≤ m * lam + 2 * m * L) := by
  intro L lam
  have hLpos : L > 0 := by omega
  dsimp only [intervalStep]
  change ((if a / L < ng ∧ ng > 0 then Nat.min (ng - 1) (b / L) + 1 - a / L else 0) = 0 →
      (if a / L < ng ∧ ng > 0 then Nat.min (ng - 1) (b / L) + 1 - a / L else 0) * m +
        (if b ≥ ng * L then b + 1 - Nat.max a (ng * L) else 0) = lam) ∧
      ((if a / L < ng ∧ ng > 0 then Nat.min (ng - 1) (b / L) + 1 - a / L else 0) ≥ 1 →
        ((if a / L < ng ∧ ng > 0 then Nat.min (ng - 1) (b / L) + 1 - a / L else 0) * m +
          (if b ≥ ng * L then b + 1 - Nat.max a (ng * L) else 0)) * L ≤ m * lam + 2 * m * L)
  by_cases hng : ng = 0
  · subst hng
    have hfalse : ¬(a / L < 0 ∧ 0 > 0) := by omega
    have hmax : Nat.max a 0 = a := Nat.max_eq_left (Nat.zero_le a)
    have hge0 : b ≥ 0 := Nat.zero_le b
    simp only [hfalse, ↓reduceIte, Nat.zero_mul, Nat.zero_add, hge0, hmax]
    exact ⟨fun _ => rfl, fun h => by omega⟩
  · have hng_pos : ng > 0 := by omega
    by_cases hfg : a / L < ng
    · -- Case c_t >= 1
      have hcond : a / L < ng ∧ ng > 0 := ⟨hfg, hng_pos⟩
      have hif : (if a / L < ng ∧ ng > 0 then Nat.min (ng - 1) (b / L) + 1 - a / L else 0) =
          Nat.min (ng - 1) (b / L) + 1 - a / L := by simp [hcond]
      rw [hif]
      have hfg_le_lg : a / L ≤ Nat.min (ng - 1) (b / L) := by
        have h1 : a / L ≤ ng - 1 := by omega
        have h2 : a / L ≤ b / L := Nat.div_le_div_right hab
        exact Nat.le_min.mpr ⟨h1, h2⟩
      have hct_pos : Nat.min (ng - 1) (b / L) + 1 - a / L ≥ 1 := by omega
      refine ⟨fun h => by omega, fun _ => ?_⟩
      -- Split on whether the interval touches the remainder (b >= ng * L)
      by_cases htouch : b ≥ ng * L
      · simp only [htouch, ↓reduceIte]
        have ha_lt : a < ng * L := (Nat.div_lt_iff_lt_mul hLpos).mp hfg
        have hmax : Nat.max a (ng * L) = ng * L := Nat.max_eq_right (Nat.le_of_lt ha_lt)
        rw [hmax]
        have hblg : ng - 1 ≤ b / L := by
          have h1 : ng * L / L ≤ b / L := Nat.div_le_div_right htouch
          rw [Nat.mul_div_cancel ng hLpos] at h1
          omega
        have hmin : Nat.min (ng - 1) (b / L) = ng - 1 := Nat.min_eq_left hblg
        rw [hmin]
        have hb' : b < ng * L + rem := hb
        have hrem' : rem < L := hrem
        have hxrem_lt : b + 1 - ng * L < L := by omega
        have hct_eq : ng - 1 + 1 - a / L = ng - a / L := by omega
        rw [hct_eq]
        -- Key integer inequality: (ng - a/L) * L <= (ng * L - a) + L
        have hdiva := Nat.div_add_mod a L
        have hmoda : a % L < L := Nat.mod_lt a hLpos
        have hctL : (ng - a / L) * L ≤ (ng * L - a) + L := by
          have hmul : (ng - a / L) * L = ng * L - (a / L) * L := Nat.sub_mul ng (a / L) L
          have hcomm : (a / L) * L = L * (a / L) := Nat.mul_comm _ _
          omega
        have hx_plus : (ng * L - a) + (b + 1 - ng * L) = lam := by omega
        have h1 : ((ng - a / L) * m + (b + 1 - ng * L)) * L =
            m * ((ng - a / L) * L) + (b + 1 - ng * L) * m + (b + 1 - ng * L) * Delta := by
          calc ((ng - a / L) * m + (b + 1 - ng * L)) * L
              = (ng - a / L) * m * L + (b + 1 - ng * L) * L := Nat.add_mul _ _ _
            _ = m * ((ng - a / L) * L) + (b + 1 - ng * L) * (m + Delta) := by
                  rw [Nat.mul_assoc, Nat.mul_comm m L, ← Nat.mul_assoc, Nat.mul_comm ((ng - a / L) * L) m]
            _ = m * ((ng - a / L) * L) + ((b + 1 - ng * L) * m + (b + 1 - ng * L) * Delta) := by
                  rw [Nat.mul_add (b + 1 - ng * L) m Delta]
            _ = m * ((ng - a / L) * L) + (b + 1 - ng * L) * m + (b + 1 - ng * L) * Delta := by
                  rw [Nat.add_assoc]
        have h2 : m * ((ng - a / L) * L) ≤ m * ((ng * L - a) + L) := Nat.mul_le_mul_left m hctL
        have h3 : (b + 1 - ng * L) * Delta ≤ L * m := by
          exact Nat.mul_le_mul (Nat.le_of_lt hxrem_lt) hD2
        have h4 : m * ((ng * L - a) + L) + (b + 1 - ng * L) * m = m * lam + m * L := by
          rw [Nat.mul_add, Nat.mul_comm (b + 1 - ng * L) m, Nat.add_right_comm, ← Nat.mul_add, hx_plus]
        have h5 : m * L + L * m = 2 * m * L := by
          rw [Nat.mul_comm L m, Nat.mul_assoc 2 m L, Nat.two_mul]
        omega
      · -- Subcase x_rem = 0: interval lies strictly inside compressed chunks!
        simp only [htouch, ↓reduceIte, Nat.add_zero]
        have hmin_le : Nat.min (ng - 1) (b / L) ≤ b / L := Nat.min_le_right _ _
        have hct_le : Nat.min (ng - 1) (b / L) + 1 - a / L ≤ b / L + 1 - a / L := by omega
        -- (b/L - a/L + 1) * L <= lam + 2 * L - 1  (actually <= lam + 2 * L!)
        have hdiva := Nat.div_add_mod a L
        have hdivb := Nat.div_add_mod b L
        have hmoda : a % L < L := Nat.mod_lt a hLpos
        have hmodb : b % L < L := Nat.mod_lt b hLpos
        have hba : a / L ≤ b / L := Nat.div_le_div_right hab
        have hctL : (Nat.min (ng - 1) (b / L) + 1 - a / L) * L ≤ lam + 2 * L := by
          have h1 : (Nat.min (ng - 1) (b / L) + 1 - a / L) * L ≤ (b / L + 1 - a / L) * L :=
            Nat.mul_le_mul_right L hct_le
          have h2 : (b / L + 1 - a / L) * L = (b / L - a / L) * L + L := by
            have : b / L + 1 - a / L = (b / L - a / L) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          have h3 : (b / L - a / L) * L = (b / L) * L - (a / L) * L := Nat.sub_mul (b / L) (a / L) L
          have hc1 : (b / L) * L = L * (b / L) := Nat.mul_comm _ _
          have hc2 : (a / L) * L = L * (a / L) := Nat.mul_comm _ _
          omega
        have hmul : (Nat.min (ng - 1) (b / L) + 1 - a / L) * m * L =
            m * ((Nat.min (ng - 1) (b / L) + 1 - a / L) * L) := by
          rw [Nat.mul_assoc, Nat.mul_comm m L, ← Nat.mul_assoc, Nat.mul_comm _ m]
        rw [hmul]
        calc m * ((Nat.min (ng - 1) (b / L) + 1 - a / L) * L)
            ≤ m * (lam + 2 * L) := Nat.mul_le_mul_left m hctL
          _ = m * lam + m * (2 * L) := Nat.mul_add m lam (2 * L)
          _ = m * lam + 2 * m * L := by rw [← Nat.mul_assoc, Nat.mul_comm m 2]
    · -- Case a / L >= ng => c_t = 0, interval sits purely in the remainder!
      have hcond : ¬(a / L < ng ∧ ng > 0) := by omega
      simp only [hcond, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      have ha_ge : a ≥ ng * L := by
        have h1 : ng ≤ a / L := by omega
        have h2 : ng * L ≤ (a / L) * L := Nat.mul_le_mul_right L h1
        have hdiva := Nat.div_add_mod a L
        have hc : (a / L) * L = L * (a / L) := Nat.mul_comm _ _
        omega
      have hb_ge : b ≥ ng * L := Nat.le_trans ha_ge hab
      have hmax : Nat.max a (ng * L) = a := Nat.max_eq_left ha_ge
      simp only [hb_ge, ↓reduceIte, hmax]
      exact ⟨fun _ => rfl, fun h => by omega⟩

/-- **Theorem 4.3 (Inductive Interval-Length Fixed Point):**
    If `lam_0 = 1` and every round satisfies either `lam_{t+1} = lam_t` or
    `lam_{t+1} * (m + Delta) <= m * lam_t + 2 * m * (m + Delta)`, then for EVERY round `t`:
    `lam_t * Delta <= 2 * m * (m + Delta)`! -/
theorem interval_invariant
    (m Delta : Nat) (hm : m ≥ 1) (hD1 : Delta ≥ 1) (hD2 : Delta ≤ m)
    (lam : Nat → Nat) (h0 : lam 0 = 1)
    (hstep : ∀ t, lam (t + 1) = lam t ∨
      lam (t + 1) * (m + Delta) ≤ m * lam t + 2 * m * (m + Delta)) :
    ∀ t, lam t * Delta ≤ 2 * m * (m + Delta) := by
  intro t
  induction t with
  | zero =>
    rw [h0, Nat.one_mul]
    have h1 : 2 * m * (m + Delta) ≥ 2 * Delta := by
      have hm1 : 2 * m ≥ 2 := by omega
      have hmd : m + Delta ≥ Delta := by omega
      calc 2 * Delta = 2 * Delta := rfl
        _ ≤ (2 * m) * (m + Delta) := Nat.mul_le_mul hm1 hmd
    omega
  | succ t ih =>
    rcases hstep t with heq | hineq
    · rw [heq]; exact ih
    · -- Multiply hineq by Delta: lam(t+1) * (m + Delta) * Delta <= m * (lam(t) * Delta) + 2*m*(m+Delta)*Delta
      --   <= m * (2*m*(m+Delta)) + 2*m*(m+Delta)*Delta = 2*m*(m+Delta)*(m+Delta)!
      -- Cancel (m + Delta) > 0 to obtain lam(t+1) * Delta <= 2 * m * (m + Delta)!
      have hLpos : m + Delta > 0 := by omega
      have h1 : lam (t + 1) * (m + Delta) * Delta ≤
          (m * lam t + 2 * m * (m + Delta)) * Delta := Nat.mul_le_mul_right Delta hineq
      have h2 : (m * lam t + 2 * m * (m + Delta)) * Delta ≤
          2 * m * (m + Delta) * (m + Delta) := by
        rw [Nat.add_mul, Nat.mul_assoc m (lam t) Delta]
        have hihm : m * (lam t * Delta) ≤ m * (2 * m * (m + Delta)) := Nat.mul_le_mul_left m ih
        have hsum : m * (2 * m * (m + Delta)) + 2 * m * (m + Delta) * Delta =
            2 * m * (m + Delta) * (m + Delta) := by
          rw [Nat.mul_comm m (2 * m * (m + Delta)), ← Nat.mul_add]
        omega
      have h3 : (lam (t + 1) * Delta) * (m + Delta) ≤ (2 * m * (m + Delta)) * (m + Delta) := by
        have hc : lam (t + 1) * (m + Delta) * Delta = (lam (t + 1) * Delta) * (m + Delta) := by
          rw [Nat.mul_right_comm]
        omega
      exact Nat.le_of_mul_le_mul_right h3 hLpos

/-- **Theorem 4.3 (Touched-Chunks Bound in Every Round):**
    If `lam = b + 1 - a` satisfies `lam * Delta <= 2 * m * L` (with `L = m + Delta`),
    then the number of touched compressed chunks `c_t` satisfies `c_t <= (2 * m) / Delta + 2`! -/
theorem touched_chunks_le
    (m Delta ng a b : Nat) (hm : m ≥ 1) (hD1 : Delta ≥ 1) (hab : a ≤ b)
    (hinv : (b + 1 - a) * Delta ≤ 2 * m * (m + Delta)) :
    (intervalStep m Delta ng a b).1 ≤ (2 * m) / Delta + 2 := by
  dsimp only [intervalStep]
  split
  · rename_i hcond
    have hLpos : m + Delta > 0 := by omega
    have hmin_le : Nat.min (ng - 1) (b / (m + Delta)) ≤ b / (m + Delta) := Nat.min_le_right _ _
    have hct_le : Nat.min (ng - 1) (b / (m + Delta)) + 1 - a / (m + Delta) ≤
        b / (m + Delta) - a / (m + Delta) + 1 := by
      have : a / (m + Delta) ≤ b / (m + Delta) := Nat.div_le_div_right hab
      omega
    -- Show b / L - a / L <= (b - a) / L + 1 <= (2 * m) / Delta + 1
    -- Equivalently: (b / L - a / L) * L <= (b - a) + L - 1 < (b + 1 - a) + L
    have hdiva := Nat.div_add_mod a (m + Delta)
    have hdivb := Nat.div_add_mod b (m + Delta)
    have hmoda : a % (m + Delta) < m + Delta := Nat.mod_lt a hLpos
    have hba : a / (m + Delta) ≤ b / (m + Delta) := Nat.div_le_div_right hab
    have hgap : (b / (m + Delta) - a / (m + Delta)) * (m + Delta) < (b + 1 - a) + (m + Delta) := by
      rw [Nat.sub_mul]
      have hc1 : (b / (m + Delta)) * (m + Delta) = (m + Delta) * (b / (m + Delta)) := Nat.mul_comm _ _
      have hc2 : (a / (m + Delta)) * (m + Delta) = (m + Delta) * (a / (m + Delta)) := Nat.mul_comm _ _
      omega
    -- Multiply hgap by Delta: (b/L - a/L) * L * Delta < (b+1-a)*Delta + L*Delta <= (2m + Delta) * L
    have hlt : (b / (m + Delta) - a / (m + Delta)) * Delta < 2 * m + Delta := by
      have h1 : (b / (m + Delta) - a / (m + Delta)) * (m + Delta) * Delta <
          ((b + 1 - a) + (m + Delta)) * Delta := Nat.mul_lt_mul_of_pos_right hgap (by omega)
      have h2 : ((b + 1 - a) + (m + Delta)) * Delta ≤ (2 * m + Delta) * (m + Delta) := by
        rw [Nat.add_mul, Nat.add_mul (2 * m) Delta (m + Delta), Nat.mul_comm Delta (m + Delta)]
        omega
      have h3 : ((b / (m + Delta) - a / (m + Delta)) * Delta) * (m + Delta) <
          (2 * m + Delta) * (m + Delta) := by
        have hc : (b / (m + Delta) - a / (m + Delta)) * (m + Delta) * Delta =
            ((b / (m + Delta) - a / (m + Delta)) * Delta) * (m + Delta) := Nat.mul_right_comm _ _ _
        omega
      exact Nat.lt_of_mul_lt_mul_right h3
    -- Since (b/L - a/L) * Delta < 2*m + Delta, dividing by Delta gives b/L - a/L <= (2*m)/Delta + 1!
    have hdiv_bound : b / (m + Delta) - a / (m + Delta) ≤ (2 * m) / Delta + 1 := by
      have hdiv2m := Nat.div_add_mod (2 * m) Delta
      have hmod2m : (2 * m) % Delta < Delta := Nat.mod_lt _ (by omega)
      have hlt2 : (b / (m + Delta) - a / (m + Delta)) * Delta < ((2 * m) / Delta + 2) * Delta := by
        rw [Nat.add_mul, Nat.mul_comm ((2 * m) / Delta) Delta]
        omega
      have hlt3 : b / (m + Delta) - a / (m + Delta) < (2 * m) / Delta + 2 :=
        Nat.lt_of_mul_lt_mul_right hlt2
      omega
    omega
  · exact Nat.zero_le _

/-- **Theorem 4.3 (Exact Width Contraction):**
    For every `W >= L_base = m + Delta`, setting `W' := (W / L_base) * m + (W % L_base)` gives
    `(W' - (L_base - 1)) * L_base <= m * (W - (L_base - 1))`! -/
theorem width_contraction
    (m Delta W : Nat) (hD1 : Delta ≥ 1) (hW : W ≥ m + Delta) :
    let L := m + Delta
    let W' := (W / L) * m + W % L
    (W' - (L - 1)) * L ≤ m * (W - (L - 1)) := by
  intro L W'
  have hLpos : L > 0 := by omega
  have hdiv := Nat.div_add_mod W L
  have hmod : W % L < L := Nat.mod_lt W hLpos
  by_cases hsmall : W' ≤ L - 1
  · have hz : W' - (L - 1) = 0 := by omega
    rw [hz, Nat.zero_mul]
    exact Nat.zero_le _
  · have h1 : (W' - (L - 1)) * L + (L - 1) * L = W' * L := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : L - 1 ≤ W')]
    have h2 : m * (W - (L - 1)) + m * (L - 1) = m * W := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : L - 1 ≤ W)]
    have h3 : W' * L = m * (L * (W / L)) + (W % L) * L := by
      change ((W / L) * m + W % L) * L = _
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm m L, ← Nat.mul_assoc,
        Nat.mul_comm (W / L) L, Nat.mul_comm (L * (W / L)) m]
    have h4 : m * W = m * (L * (W / L)) + m * (W % L) := by
      calc m * W = m * (L * (W / L) + W % L) := congrArg (m * ·) hdiv.symm
        _ = m * (L * (W / L)) + m * (W % L) := Nat.mul_add _ _ _
    have h5 : (W % L) * L + m * (L - 1) ≤ m * (W % L) + (L - 1) * L := by
      have hA : (W % L) * L = (W % L) * m + (W % L) * Delta := Nat.mul_add _ _ _
      have hB : (L - 1) * L = (L - 1) * m + (L - 1) * Delta := Nat.mul_add _ _ _
      have hC : (W % L) * Delta ≤ (L - 1) * Delta := Nat.mul_le_mul_right Delta (by omega)
      have hc1 : (W % L) * m = m * (W % L) := Nat.mul_comm _ _
      have hc2 : (L - 1) * m = m * (L - 1) := Nat.mul_comm _ _
      omega
    omega

end HintedLattice.DeltaCompression
