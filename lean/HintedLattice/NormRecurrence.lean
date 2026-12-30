/-
  HintedLattice/NormRecurrence.lean

  Formal machine-checked proofs (pure Lean 4 Core, no external dependencies) of:
    1. Theorem 3.8 (Closed-Form Non-Asymptotic Norm Recurrence & Eq. (15)):
         - Unrolling B_h <= Lambda * B_{h-1} + A with k * A <= (Lambda + k * ell_b^r) * B_mx
           yields k * B_h <= Lambda^(h-1) * (k * B_1 + 2 * B_mx) whenever
           Lambda >= 12 * k * ell_b^r and Lambda >= 48;
         - Deriving Lambda >= 12 * k * ell_b^r and Lambda >= 48 from r >= 2, ell_b >= 2,
           T >= 2 * k * (ell_b + ell_b^2), and substituting into Eq. (10) yields Eq. (15).
    2. Theorem 3.8 (Unique Global Integer Minimizer r = 3 of C(r) and Universal Envelopes):
         Proves over Nat (algebraically equivalent via monotonicity of log_2 to
         C(3) < C(r), C_narrow(3) < C_narrow(r), and their universal k <= m envelopes):
           - r^7 < 3^(2r+1) for every integer r >= 2 with r != 3 (via (r+1)^7 < 9*r^7);
           - r^11 < 3^(3r+2) and r^15 < 3^(4r+3) for every integer r >= 2 with r != 3;
           - Helper ordering C(3) < C(4) < C(5) < C(2) via 2^7 < 3^5, 4^7 < 3^9, 5^9 < 4^11, 2^11 < 5^5.
    3. Remark 3.9 (Uncached Direct-M' Global Integer Optimality at r = 3):
         Proves over Nat for every integer r >= 2 with r != 3:
           - r^13 < 3^(4r+1) (equivalent to C_dir(3) = 39/log_2 3 < 3(4r+1)/log_2 r = C_dir(r));
           - r^10 < 3^(3r+1) (equivalent to universal 60/log_2 3 < 6(3r+1)/log_2 r);
           - Helper ordering C_dir(3) < C_dir(4) < C_dir(2) < C_dir(5) via
             4^13 < 3^17, 51 < 54 (25.5 < 27), and 5^3 < 2^7.
-/

namespace HintedLattice.NormRecurrence

/-- Geometric sum inequality over `Nat`: for `L >= 2`, `(L - 1) * ∑_{j < n} L^j + 1 = L^n`. -/
def geomSum (L : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomSum L n + L ^ n

theorem geomSum_identity (L n : Nat) (hL : L ≥ 1) :
    (L - 1) * geomSum L n + 1 = L ^ n := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    simp only [geomSum, Nat.mul_add]
    have hpow : L ^ (n + 1) = L ^ n * L := Nat.pow_succ L n
    have h1 : (L - 1) * L ^ n + L ^ n = L ^ (n + 1) := by
      rw [hpow, Nat.mul_comm (L ^ n) L]
      have : (L - 1) * L ^ n + 1 * L ^ n = ((L - 1) + 1) * L ^ n := (Nat.add_mul (L - 1) 1 (L ^ n)).symm
      rw [Nat.one_mul] at this
      rw [this, Nat.sub_add_cancel hL]
    omega

/-- Exact unrolling of any affine recurrence `B (t + 1) <= L * B t + A`. -/
theorem affine_unroll (L A : Nat) (B : Nat → Nat)
    (hstep : ∀ t, B (t + 1) ≤ L * B t + A) :
    ∀ t, B t ≤ L ^ t * B 0 + A * geomSum L t := by
  intro t
  induction t with
  | zero => simp [geomSum]
  | succ t ih =>
    have hs := hstep t
    have h1 : L * B t ≤ L * (L ^ t * B 0 + A * geomSum L t) := Nat.mul_le_mul_left L ih
    have h2 : L * (L ^ t * B 0 + A * geomSum L t) + A =
        L ^ (t + 1) * B 0 + A * (L * geomSum L t + 1) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ', Nat.mul_left_comm L A]
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have hgeom : ∀ m, L * geomSum L m + 1 = geomSum L (m + 1) := by
      intro m
      induction m with
      | zero => simp [geomSum]
      | succ m ihg =>
        simp only [geomSum]
        rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (L * L ^ m) 1, ← Nat.add_assoc, ihg,
          ← Nat.pow_succ']
        simp only [geomSum]
    rw [hgeom t] at h2
    omega

/-- **Theorem 3.8 (Recurrence Unrolling Step over `Nat`):**
    If `B (t + 1) <= Lambda * B t + A` where `k * A <= (Lambda + k * ell_r) * B_mx`,
    `Lambda >= 12 * k * ell_r`, and `Lambda >= 48`, then for all `t`:
    `k * B t <= Lambda^t * (k * B 0 + 2 * B_mx)`. -/
theorem norm_recurrence_unroll
    (Lambda k ell_r B_mx : Nat) (B : Nat → Nat)
    (hLam1 : Lambda ≥ 12 * k * ell_r) (hLam2 : Lambda ≥ 48)
    (A : Nat) (hA : k * A ≤ (Lambda + k * ell_r) * B_mx)
    (hstep : ∀ t, B (t + 1) ≤ Lambda * B t + A) (t : Nat) :
    k * B t ≤ Lambda ^ t * (k * B 0 + 2 * B_mx) := by
  have hunroll := affine_unroll Lambda A B hstep t
  have hmul : k * B t ≤ Lambda ^ t * (k * B 0) + (k * A) * geomSum Lambda t := by
    have h0 := Nat.mul_le_mul_left k hunroll
    rw [Nat.mul_add, Nat.mul_left_comm k (Lambda ^ t), ← Nat.mul_assoc k A] at h0
    exact h0
  -- Show (k * A) * geomSum Lambda t <= Lambda^t * (2 * B_mx)
  -- Since (Lambda - 1) * geomSum Lambda t <= Lambda^t and
  --   Lambda + k * ell_r <= 2 * (Lambda - 1)  (as Lambda >= 48 and 12 * k * ell_r <= Lambda).
  have h12 : 12 * k * ell_r = 12 * (k * ell_r) := Nat.mul_assoc 12 k ell_r
  have hcoeff : Lambda + k * ell_r ≤ 2 * (Lambda - 1) := by omega
  have hgs : (Lambda - 1) * geomSum Lambda t ≤ Lambda ^ t := by
    have := geomSum_identity Lambda t (by omega)
    omega
  have htail : (k * A) * geomSum Lambda t ≤ Lambda ^ t * (2 * B_mx) := by
    have h1 : (k * A) * geomSum Lambda t ≤ ((Lambda + k * ell_r) * B_mx) * geomSum Lambda t :=
      Nat.mul_le_mul_right _ hA
    have h2 : ((Lambda + k * ell_r) * B_mx) * geomSum Lambda t ≤
        ((2 * (Lambda - 1)) * B_mx) * geomSum Lambda t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
    have h3 : ((2 * (Lambda - 1)) * B_mx) * geomSum Lambda t =
        ((Lambda - 1) * geomSum Lambda t) * (2 * B_mx) := by
      have : 2 * (Lambda - 1) * B_mx * geomSum Lambda t =
          (Lambda - 1) * geomSum Lambda t * (2 * B_mx) := by
        calc 2 * (Lambda - 1) * B_mx * geomSum Lambda t
            = (Lambda - 1) * (2 * B_mx) * geomSum Lambda t := by
                rw [Nat.mul_comm 2 (Lambda - 1), Nat.mul_assoc (Lambda - 1) 2 B_mx]
          _ = (Lambda - 1) * geomSum Lambda t * (2 * B_mx) := by
                rw [Nat.mul_right_comm]
      exact this
    have h4 : ((Lambda - 1) * geomSum Lambda t) * (2 * B_mx) ≤ Lambda ^ t * (2 * B_mx) :=
      Nat.mul_le_mul_right _ hgs
    omega
  rw [Nat.mul_add]
  omega

/-- **Theorem 3.8 (Closed-Form Trapdoor Bound Eq. (15) over `Nat`):**
    From `r >= 2`, `ell_b >= 2`, `k >= 1`, `m_com >= 1`, `m_g >= 1`, `T >= 2 * k * (ell_b + ell_b^2)`,
    `Lambda = T * m_com * m_g * k * ell_b^r`, the Lemma 3.5 recurrence Eq. (9) starting at `B 0 <= B_r`,
    and the Theorem 3.6 trapdoor bound Eq. (10) `Z_norm <= m_com * m_g^2 * k^2 * B (h - 1) + ell_b^r * B_mx`,
    proves Eq. (15) (cleared of denominator `k`):
      `k * Z_norm <= m_com * m_g^2 * k^2 * Lambda^(h - 1) * (k * B_r + 2 * B_mx) + k * ell_b^r * B_mx`. -/
theorem closed_form_trapdoor_bound
    (r ell_b k m_com m_g T T1 B_mx1 B_mx h Z_norm : Nat) (B : Nat → Nat)
    (hr : r ≥ 2) (hlb : ell_b ≥ 2) (hk : k ≥ 1) (hmc : m_com ≥ 1) (hmg : m_g ≥ 1)
    (hT : T ≥ 2 * k * (ell_b + ell_b * ell_b))
    (hBase : B 0 ≤ (T1 * m_com * m_g + 1) * 2 ^ r * B_mx1)
    (hStep : ∀ t, B (t + 1) ≤ T * m_com * m_g * ell_b ^ r * (k * B t + B_mx) + ell_b ^ r * B_mx)
    (hTrap : Z_norm ≤ m_com * (m_g * m_g) * (k * k) * B (h - 1) + ell_b ^ r * B_mx) :
    let Lambda := T * m_com * m_g * k * ell_b ^ r
    let B_r := (T1 * m_com * m_g + 1) * 2 ^ r * B_mx1
    k * Z_norm ≤
      m_com * (m_g * m_g) * (k * k) * Lambda ^ (h - 1) * (k * B_r + 2 * B_mx) +
      k * (ell_b ^ r * B_mx) := by
  intro Lambda B_r
  have h12k : 12 * k ≤ T := by
    have hlb6 : 6 ≤ ell_b + ell_b * ell_b := by
      have : 2 * 2 ≤ ell_b * ell_b := Nat.mul_le_mul hlb hlb
      omega
    have hmul : 2 * k * 6 ≤ 2 * k * (ell_b + ell_b * ell_b) := Nat.mul_le_mul_left (2 * k) hlb6
    have h12 : 2 * k * 6 = 12 * k := by omega
    omega
  have hmc_mg : 1 ≤ m_com * m_g := Nat.mul_pos hmc hmg
  have hLam1 : Lambda ≥ 12 * k * ell_b ^ r := by
    have h1 : 12 * k * 1 ≤ T * (m_com * m_g) := Nat.mul_le_mul h12k hmc_mg
    have h2 : 12 * k * 1 * 1 ≤ T * (m_com * m_g) * k := Nat.mul_le_mul h1 hk
    have h3 : (12 * k * 1 * 1) * ell_b ^ r ≤ (T * (m_com * m_g) * k) * ell_b ^ r :=
      Nat.mul_le_mul_right (ell_b ^ r) h2
    have hL : (T * (m_com * m_g) * k) * ell_b ^ r = Lambda := by
      simp only [Lambda, Nat.mul_assoc]
    have hR : (12 * k * 1 * 1) * ell_b ^ r = 12 * k * ell_b ^ r := by simp
    rw [hL, hR] at h3
    exact h3
  have hell4 : 4 ≤ ell_b ^ r := by
    have h1 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    have h2 : 2 ^ r ≤ ell_b ^ r := Nat.pow_le_pow_left hlb r
    omega
  have hLam2 : Lambda ≥ 48 := by
    have h1 : 12 * 1 ≤ 12 * k := Nat.mul_le_mul_left 12 hk
    have h2 : (12 * 1) * 4 ≤ (12 * k) * ell_b ^ r := Nat.mul_le_mul h1 hell4
    omega
  let A := T * m_com * m_g * ell_b ^ r * B_mx + ell_b ^ r * B_mx
  have hstep_affine : ∀ t, B (t + 1) ≤ Lambda * B t + A := by
    intro t
    have hs := hStep t
    have hrew : T * m_com * m_g * ell_b ^ r * (k * B t + B_mx) + ell_b ^ r * B_mx =
        Lambda * B t + A := by
      simp only [Lambda, A, Nat.mul_add]
      have hterm : T * m_com * m_g * ell_b ^ r * (k * B t) = T * m_com * m_g * k * ell_b ^ r * B t := by
        calc T * m_com * m_g * ell_b ^ r * (k * B t)
            = T * m_com * m_g * ell_b ^ r * k * B t := by rw [← Nat.mul_assoc]
          _ = T * m_com * m_g * k * ell_b ^ r * B t := by rw [Nat.mul_right_comm (T * m_com * m_g) (ell_b ^ r) k]
      rw [hterm, Nat.add_assoc]
    omega
  have hA : k * A ≤ (Lambda + k * ell_b ^ r) * B_mx := by
    have heq : k * A = (Lambda + k * ell_b ^ r) * B_mx := by
      simp only [A, Lambda, Nat.mul_add, Nat.add_mul]
      have h1 : k * (T * m_com * m_g * ell_b ^ r * B_mx) = T * m_com * m_g * k * ell_b ^ r * B_mx := by
        calc k * (T * m_com * m_g * ell_b ^ r * B_mx)
            = k * (T * m_com * m_g * ell_b ^ r) * B_mx := by rw [← Nat.mul_assoc]
          _ = (T * m_com * m_g * ell_b ^ r) * k * B_mx := by rw [Nat.mul_comm k]
          _ = T * m_com * m_g * k * ell_b ^ r * B_mx := by rw [Nat.mul_right_comm (T * m_com * m_g) (ell_b ^ r) k]
      have h2 : k * (ell_b ^ r * B_mx) = k * ell_b ^ r * B_mx := by rw [← Nat.mul_assoc]
      rw [h1, h2]
    exact Nat.le_of_eq heq
  have hunr := norm_recurrence_unroll Lambda k (ell_b ^ r) B_mx B hLam1 hLam2 A hA hstep_affine (h - 1)
  have hbase_k : k * B 0 + 2 * B_mx ≤ k * B_r + 2 * B_mx :=
    Nat.add_le_add_right (Nat.mul_le_mul_left k hBase) (2 * B_mx)
  have hBk : k * B (h - 1) ≤ Lambda ^ (h - 1) * (k * B_r + 2 * B_mx) :=
    Nat.le_trans hunr (Nat.mul_le_mul_left (Lambda ^ (h - 1)) hbase_k)
  have hZmul : k * Z_norm ≤ m_com * (m_g * m_g) * (k * k) * (k * B (h - 1)) + k * (ell_b ^ r * B_mx) := by
    have h0 := Nat.mul_le_mul_left k hTrap
    rw [Nat.mul_add, Nat.mul_left_comm k (m_com * (m_g * m_g) * (k * k)) (B (h - 1))] at h0
    exact h0
  have hmain := Nat.mul_le_mul_left (m_com * (m_g * m_g) * (k * k)) hBk
  rw [← Nat.mul_assoc (m_com * (m_g * m_g) * (k * k)) (Lambda ^ (h - 1))] at hmain
  omega

/-! ### Theorem 3.8: Unique Global Integer Minimizer r = 3 of C(r) = 6(2r+1)/log_2(r) -/

/-- Exact comparison `C(3) < C(2)`: equivalent to `2^7 < 3^5` (`128 < 243`). -/
theorem arity3_beats_arity2 : 2 ^ 7 < 3 ^ (2 * 2 + 1) := by decide

/-- Exact comparison `C(3) < C(4)`: equivalent to `4^7 < 3^9` (`16384 < 19683`). -/
theorem arity3_beats_arity4 : 4 ^ 7 < 3 ^ (2 * 4 + 1) := by decide

/-- Exact bundled ordering `C(3) < C(4) < C(5) < C(2)` over `Nat`:
    `2^7 < 3^5`, `4^7 < 3^9`, `5^9 < 4^11`, and `2^11 < 5^5`. -/
theorem arity_ordering_exact :
    2 ^ 7 < 3 ^ (2 * 2 + 1) ∧
    4 ^ 7 < 3 ^ (2 * 4 + 1) ∧
    5 ^ (2 * 4 + 1) < 4 ^ (2 * 5 + 1) ∧
    2 ^ (2 * 5 + 1) < 5 ^ (2 * 2 + 1) := by decide

/-- Key step inequality for `r >= 4`: `(r + 1)^7 < 9 * r^7`. -/
theorem succ_pow7_lt_nine_pow7 (r : Nat) (hr : r ≥ 4) :
    (r + 1) ^ 7 < 9 * r ^ 7 := by
  -- Since r >= 4, 4*(r+1) <= 5*r, so 4^7 * (r+1)^7 <= 5^7 * r^7 = 78125 * r^7 < 147456 * r^7 = 9 * 4^7 * r^7
  have hlin : 4 * (r + 1) ≤ 5 * r := by omega
  have hpow : (4 * (r + 1)) ^ 7 ≤ (5 * r) ^ 7 := Nat.pow_le_pow_left hlin 7
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hconst : 5 ^ 7 < 9 * 4 ^ 7 := by decide
  have hrpos : 0 < r ^ 7 := Nat.pow_pos (by omega)
  have hstrict : 5 ^ 7 * r ^ 7 < (9 * 4 ^ 7) * r ^ 7 := Nat.mul_lt_mul_of_pos_right hconst hrpos
  have hcomb : 4 ^ 7 * (r + 1) ^ 7 < 4 ^ 7 * (9 * r ^ 7) := by
    have : (9 * 4 ^ 7) * r ^ 7 = 4 ^ 7 * (9 * r ^ 7) := by
      rw [Nat.mul_comm 9 (4 ^ 7), Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- **Theorem 3.8 (Global Optimality of Ternary Merging `r = 3`):**
    For every integer `r >= 2` with `r ≠ 3`, `r^7 < 3^(2r+1)`,
    which is algebraically equivalent to `C(3) = 42 / log_2 3 < 6(2r+1) / log_2 r = C(r)`
    (and simultaneously `C_narrow(3) < C_narrow(r)`). -/
theorem arity3_unique_global_min (r : Nat) (hr : r ≥ 2) (hne : r ≠ 3) :
    r ^ 7 < 3 ^ (2 * r + 1) := by
  by_cases h2 : r = 2
  · subst h2; exact arity3_beats_arity2
  · have hr4 : r ≥ 4 := by omega
    -- Induction on d = r - 4
    obtain ⟨d, rfl⟩ : ∃ d, r = d + 4 := ⟨r - 4, by omega⟩
    induction d with
    | zero => exact arity3_beats_arity4
    | succ d ih =>
      have hstep := succ_pow7_lt_nine_pow7 (d + 4) (by omega)
      have hih := ih (by omega) (by omega) (by omega) (by omega)
      have hexp : 3 ^ (2 * (d + 1 + 4) + 1) = 9 * 3 ^ (2 * (d + 4) + 1) := by
        have h1 : 2 * (d + 1 + 4) + 1 = (2 * (d + 4) + 1) + 2 := by omega
        rw [h1, Nat.pow_add, Nat.mul_comm]
      rw [hexp]
      have hmul : 9 * (d + 4) ^ 7 < 9 * 3 ^ (2 * (d + 4) + 1) :=
        Nat.mul_lt_mul_of_pos_left hih (by decide)
      have hadd : d + 1 + 4 = (d + 4) + 1 := by omega
      rw [hadd]
      exact Nat.lt_trans hstep hmul

/-- Key step inequalities for `r >= 4` in the universal `k <= m` regime:
    `(r + 1)^11 < 27 * r^11` and `(r + 1)^15 < 81 * r^15`. -/
theorem succ_pow11_lt_27_pow11 (r : Nat) (hr : r ≥ 4) :
    (r + 1) ^ 11 < 27 * r ^ 11 := by
  have hlin : 4 * (r + 1) ≤ 5 * r := by omega
  have hpow : (4 * (r + 1)) ^ 11 ≤ (5 * r) ^ 11 := Nat.pow_le_pow_left hlin 11
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hconst : 5 ^ 11 < 27 * 4 ^ 11 := by decide
  have hrpos : 0 < r ^ 11 := Nat.pow_pos (by omega)
  have hstrict : 5 ^ 11 * r ^ 11 < (27 * 4 ^ 11) * r ^ 11 := Nat.mul_lt_mul_of_pos_right hconst hrpos
  have hcomb : 4 ^ 11 * (r + 1) ^ 11 < 4 ^ 11 * (27 * r ^ 11) := by
    have : (27 * 4 ^ 11) * r ^ 11 = 4 ^ 11 * (27 * r ^ 11) := by
      rw [Nat.mul_comm 27 (4 ^ 11), Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

theorem succ_pow15_lt_81_pow15 (r : Nat) (hr : r ≥ 4) :
    (r + 1) ^ 15 < 81 * r ^ 15 := by
  have hlin : 4 * (r + 1) ≤ 5 * r := by omega
  have hpow : (4 * (r + 1)) ^ 15 ≤ (5 * r) ^ 15 := Nat.pow_le_pow_left hlin 15
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hconst : 5 ^ 15 < 81 * 4 ^ 15 := by decide
  have hrpos : 0 < r ^ 15 := Nat.pow_pos (by omega)
  have hstrict : 5 ^ 15 * r ^ 15 < (81 * 4 ^ 15) * r ^ 15 := Nat.mul_lt_mul_of_pos_right hconst hrpos
  have hcomb : 4 ^ 15 * (r + 1) ^ 15 < 4 ^ 15 * (81 * r ^ 15) := by
    have : (81 * 4 ^ 15) * r ^ 15 = 4 ^ 15 * (81 * r ^ 15) := by
      rw [Nat.mul_comm 81 (4 ^ 15), Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- **Theorem 3.8 (Universal `k <= m` Global Optimality of Ternary Merging `r = 3`):**
    For every integer `r >= 2` with `r ≠ 3`,
      - `r^11 < 3^(3r + 2)` (equivalent to `66 / log_2 3 < 6(3r+2) / log_2 r`), and
      - `r^15 < 3^(4r + 3)` (equivalent to `30 / log_2 3 < (8r+6) / log_2 r`). -/
theorem arity3_unique_global_min_universal (r : Nat) (hr : r ≥ 2) (hne : r ≠ 3) :
    r ^ 11 < 3 ^ (3 * r + 2) ∧ r ^ 15 < 3 ^ (4 * r + 3) := by
  by_cases h2 : r = 2
  · subst h2; decide
  · have hr4 : r ≥ 4 := by omega
    obtain ⟨d, rfl⟩ : ∃ d, r = d + 4 := ⟨r - 4, by omega⟩
    induction d with
    | zero => decide
    | succ d ih =>
      rcases ih (by omega) (by omega) (by omega) (by omega) with ⟨ih11, ih15⟩
      have hadd : d + 1 + 4 = (d + 4) + 1 := by omega
      constructor
      · have hstep := succ_pow11_lt_27_pow11 (d + 4) (by omega)
        have hexp : 3 ^ (3 * (d + 1 + 4) + 2) = 27 * 3 ^ (3 * (d + 4) + 2) := by
          have h1 : 3 * (d + 1 + 4) + 2 = (3 * (d + 4) + 2) + 3 := by omega
          rw [h1, Nat.pow_add, Nat.mul_comm]
        rw [hexp, hadd]
        exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih11 (by decide))
      · have hstep := succ_pow15_lt_81_pow15 (d + 4) (by omega)
        have hexp : 3 ^ (4 * (d + 1 + 4) + 3) = 81 * 3 ^ (4 * (d + 4) + 3) := by
          have h1 : 4 * (d + 1 + 4) + 3 = (4 * (d + 4) + 3) + 4 := by omega
          rw [h1, Nat.pow_add, Nat.mul_comm]
        rw [hexp, hadd]
        exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih15 (by decide))

/-- Key step inequalities for `r >= 4` in Remark 3.9 (uncached direct-M' trade-off):
    `(r + 1)^13 < 81 * r^13` and `(r + 1)^10 < 27 * r^10`. -/
theorem succ_pow13_lt_81_pow13 (r : Nat) (hr : r ≥ 4) :
    (r + 1) ^ 13 < 81 * r ^ 13 := by
  have hlin : 4 * (r + 1) ≤ 5 * r := by omega
  have hpow : (4 * (r + 1)) ^ 13 ≤ (5 * r) ^ 13 := Nat.pow_le_pow_left hlin 13
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hconst : 5 ^ 13 < 81 * 4 ^ 13 := by decide
  have hrpos : 0 < r ^ 13 := Nat.pow_pos (by omega)
  have hstrict : 5 ^ 13 * r ^ 13 < (81 * 4 ^ 13) * r ^ 13 := Nat.mul_lt_mul_of_pos_right hconst hrpos
  have hcomb : 4 ^ 13 * (r + 1) ^ 13 < 4 ^ 13 * (81 * r ^ 13) := by
    have : (81 * 4 ^ 13) * r ^ 13 = 4 ^ 13 * (81 * r ^ 13) := by
      rw [Nat.mul_comm 81 (4 ^ 13), Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

theorem succ_pow10_lt_27_pow10 (r : Nat) (hr : r ≥ 4) :
    (r + 1) ^ 10 < 27 * r ^ 10 := by
  have hlin : 4 * (r + 1) ≤ 5 * r := by omega
  have hpow : (4 * (r + 1)) ^ 10 ≤ (5 * r) ^ 10 := Nat.pow_le_pow_left hlin 10
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hconst : 5 ^ 10 < 27 * 4 ^ 10 := by decide
  have hrpos : 0 < r ^ 10 := Nat.pow_pos (by omega)
  have hstrict : 5 ^ 10 * r ^ 10 < (27 * 4 ^ 10) * r ^ 10 := Nat.mul_lt_mul_of_pos_right hconst hrpos
  have hcomb : 4 ^ 10 * (r + 1) ^ 10 < 4 ^ 10 * (27 * r ^ 10) := by
    have : (27 * 4 ^ 10) * r ^ 10 = 4 ^ 10 * (27 * r ^ 10) := by
      rw [Nat.mul_comm 27 (4 ^ 10), Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-- Exact helper ordering `C_dir(3) < C_dir(4) < C_dir(2) < C_dir(5)` over `Nat`:
    `4^13 < 3^17`, `51 < 54` (`25.5 < 27`), and `5^3 < 2^7`. -/
theorem arity_direct_Mprime_ordering_exact :
    4 ^ 13 < 3 ^ 17 ∧ 51 < 54 ∧ 5 ^ 3 < 2 ^ 7 := by decide

/-- **Remark 3.9 (Uncached Direct-M' Global Integer Optimality at `r = 3`):**
    For every integer `r >= 2` with `r ≠ 3`:
      - `r^13 < 3^(4r + 1)` (equivalent to `C_dir(3) = 39 / log_2 3 < 3(4r+1) / log_2 r = C_dir(r)`),
      - `r^10 < 3^(3r + 1)` (equivalent to universal `60 / log_2 3 < 6(3r+1) / log_2 r`). -/
theorem arity3_direct_Mprime_min (r : Nat) (hr : r ≥ 2) (hne : r ≠ 3) :
    r ^ 13 < 3 ^ (4 * r + 1) ∧
    r ^ 10 < 3 ^ (3 * r + 1) := by
  by_cases h2 : r = 2
  · subst h2; exact ⟨by decide, by decide⟩
  · have hr4 : r ≥ 4 := by omega
    obtain ⟨d, rfl⟩ : ∃ d, r = d + 4 := ⟨r - 4, by omega⟩
    induction d with
    | zero => decide
    | succ d ih =>
      rcases ih (by omega) (by omega) (by omega) (by omega) with ⟨ih13, ih10⟩
      have hadd : d + 1 + 4 = (d + 4) + 1 := by omega
      constructor
      · have hstep := succ_pow13_lt_81_pow13 (d + 4) (by omega)
        have hexp : 3 ^ (4 * (d + 1 + 4) + 1) = 81 * 3 ^ (4 * (d + 4) + 1) := by
          have h1 : 4 * (d + 1 + 4) + 1 = (4 * (d + 4) + 1) + 4 := by omega
          rw [h1, Nat.pow_add, Nat.mul_comm]
        rw [hexp, hadd]
        exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih13 (by decide))
      · have hstep := succ_pow10_lt_27_pow10 (d + 4) (by omega)
        have hexp : 3 ^ (3 * (d + 1 + 4) + 1) = 27 * 3 ^ (3 * (d + 4) + 1) := by
          have h1 : 3 * (d + 1 + 4) + 1 = (3 * (d + 4) + 1) + 3 := by omega
          rw [h1, Nat.pow_add, Nat.mul_comm]
        rw [hexp, hadd]
        exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih10 (by decide))

end HintedLattice.NormRecurrence
