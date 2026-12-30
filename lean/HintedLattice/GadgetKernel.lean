/-
  HintedLattice/GadgetKernel.lean

  Formal machine-checked proofs (pure Lean 4 Core, no external dependencies) of:
    1. Lemma 2.2 (Full-Rank Gadget Kernel S for every integer modulus q >= 2):
         - G * S == 0 (mod q)
         - ||S||_inf <= 2 and max_j ||S_{:,j}||_1 <= k + 1
         - Closed-form O(k) integer left-inverse of S_1 over Z (no rational
           matrix inversion needed):
             q * e_0 = w_{k-1} + sum_{j=0}^{k-2} floor(q / 2^(j+1)) * w_j
           and forward recurrence e_{j+1} = 2 * e_j - w_j, proving injectivity of S
           over Z (and Q) for all q >= 2.
    2. Theorem 4.4 Part 1 (Direct Exact Search LWE Secret Recovery for all q >= 2):
         - Given y^T == s * g^T + e_tilde^T (mod q) with 2*(k+1)*||e_tilde||_inf < q,
           centering w = center_q(y^T * S_1) recovers w = e_tilde^T * S_1 identically
           over Z, recovers e_tilde_0 exactly via the closed-form integer dot product,
           and recovers (y_0 - e_tilde_0) mod q = s mod q identically for every prime
           or composite modulus q >= 2.
-/

namespace HintedLattice.GadgetKernel

/-- Finite integer sum over `i ∈ {0, ..., n - 1}`. -/
def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n (fun i => f i.castSucc) + f (Fin.last n)

/-- Finite natural-number sum over `i ∈ {0, ..., n - 1}`. -/
def sumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumInt, ih]

theorem sumInt_add (n : Nat) (f g : Fin n → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp [sumInt, ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp [sumInt, ih, Int.mul_add]

theorem sumInt_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumInt, h (Fin.last n)]
    exact ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)

theorem sumInt_natAbs_le (n : Nat) (f : Fin n → Int) :
    (sumInt n f).natAbs ≤ sumNat n (fun i => (f i).natAbs) := by
  induction n with
  | zero => simp [sumInt, sumNat]
  | succ n ih =>
    simp only [sumInt, sumNat]
    have h1 := Int.natAbs_add_le (sumInt n (fun i => f i.castSucc)) (f (Fin.last n))
    have h2 := ih (fun i => f i.castSucc)
    omega

theorem sumNat_le_of_le (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp [sumNat, ih, Nat.succ_mul]

/-- Last column of the 1D gadget kernel block `S_1 ∈ Z^{k x k}`:
    for `q = 2^k`, `(0, ..., 0, 2)^T`; for `2^(k-1) < q < 2^k`, binary bits of `q`. -/
def lastCol (q k : Nat) (t : Nat) : Int :=
  if q = 2 ^ k then
    if t + 1 = k then 2 else 0
  else
    ((q / 2 ^ t) % 2 : Nat)

/-- Entry `(t, j)` of the 1D gadget kernel block `S_1 ∈ Z^{k x k}` (Lemma 2.2). -/
def S1Entry (q k : Nat) (t j : Fin k) : Int :=
  if j.val + 1 < k then
    if t.val = j.val then 2
    else if t.val = j.val + 1 then -1
    else 0
  else
    lastCol q k t.val

/-- Right-multiplication `v^T * S_1` for `v : Fin k → Int`. -/
def mulS1 (q k : Nat) (v : Fin k → Int) (j : Fin k) : Int :=
  sumInt k (fun t => v t * S1Entry q k t j)

/-- Primitive gadget row `g_t = 2^t`. -/
def gEntry (t : Nat) : Int := (2 ^ t : Nat)

/-- Binary reconstruction identity: `∑_{t < k} ((q / 2^t) % 2) * 2^t = q % 2^k`. -/
theorem binary_decomp_sum (q k : Nat) :
    sumInt k (fun t => (((q / 2 ^ t.val) % 2 : Nat) : Int) * (2 ^ t.val : Nat)) =
      ((q % 2 ^ k : Nat) : Int) := by
  induction k with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hmod : q % 2 ^ (k + 1) = q % 2 ^ k + ((q / 2 ^ k) % 2) * 2 ^ k := by
      have hdiv := Nat.div_add_mod q (2 ^ k)
      have hdiv2 := Nat.div_add_mod (q / 2 ^ k) 2
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have h1 : q = 2 ^ (k + 1) * ((q / 2 ^ k) / 2) + (((q / 2 ^ k) % 2) * 2 ^ k + q % 2 ^ k) := by
        calc q = 2 ^ k * (q / 2 ^ k) + q % 2 ^ k := hdiv.symm
          _ = 2 ^ k * (2 * ((q / 2 ^ k) / 2) + (q / 2 ^ k) % 2) + q % 2 ^ k := by rw [hdiv2]
          _ = (2 ^ k * 2) * ((q / 2 ^ k) / 2) + ((q / 2 ^ k) % 2 * 2 ^ k + q % 2 ^ k) := by
                rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) ((q / 2 ^ k) % 2), Nat.add_assoc]
          _ = 2 ^ (k + 1) * ((q / 2 ^ k) / 2) + (((q / 2 ^ k) % 2) * 2 ^ k + q % 2 ^ k) := by rw [← hpow]
      have hlt : ((q / 2 ^ k) % 2) * 2 ^ k + q % 2 ^ k < 2 ^ (k + 1) := by
        have hm1 : q % 2 ^ k < 2 ^ k := Nat.mod_lt q (Nat.two_pow_pos k)
        have hm2 : (q / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hm3 : ((q / 2 ^ k) % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        rw [hpow]; omega
      have h2 : q % 2 ^ (k + 1) = ((q / 2 ^ k) % 2) * 2 ^ k + q % 2 ^ k := by
        have hqmod : q % 2 ^ (k + 1) =
            (2 ^ (k + 1) * ((q / 2 ^ k) / 2) + (((q / 2 ^ k) % 2) * 2 ^ k + q % 2 ^ k)) % 2 ^ (k + 1) :=
          congrArg (· % 2 ^ (k + 1)) h1
        rw [hqmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      omega
    rw [hmod, Int.natCast_add, Int.natCast_mul]

/-- Key dot product of `g^T` with `lastCol q k`: equals `q` exactly over `Z`! -/
theorem gadget_dot_lastCol (q k : Nat) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k) :
    sumInt k (fun t => gEntry t.val * lastCol q k t.val) = (q : Int) := by
  by_cases hpow : q = 2 ^ k
  · -- Power-of-2 case: lastCol is 2 at t = k - 1 and 0 elsewhere
    have hsplit : ∀ (m : Nat) (hm : m ≤ k),
        sumInt m (fun t => gEntry t.val * lastCol q k t.val) =
          if m = k then (2 ^ k : Nat) else 0 := by
      intro m hm
      induction m with
      | zero =>
        have hne : (0 : Nat) ≠ k := by omega
        simp [sumInt, hne]
      | succ m ih =>
        simp only [sumInt, Fin.val_castSucc, Fin.val_last]
        have ih' := ih (by omega)
        have hne : m ≠ k := by omega
        simp [hne] at ih'
        rw [ih']
        simp only [lastCol, hpow, ↓reduceIte, gEntry]
        by_cases hmk : m + 1 = k
        · simp [hmk]
          have : 2 ^ m * 2 = 2 ^ (m + 1) := by rw [Nat.pow_succ]
          rw [← hmk]
          omega
        · simp [hmk]
    have hres := hsplit k (Nat.le_refl k)
    simp only [↓reduceIte] at hres
    rw [hres, hpow]
  · -- Non-power-of-2 case: q < 2^k, so q % 2^k = q
    have hq_lt : q < 2 ^ k := by omega
    have hcongr : sumInt k (fun t => gEntry t.val * lastCol q k t.val) =
        sumInt k (fun t => (((q / 2 ^ t.val) % 2 : Nat) : Int) * (2 ^ t.val : Nat)) := by
      apply sumInt_congr
      intro t
      simp only [lastCol, hpow, ↓reduceIte, gEntry]
      exact Int.mul_comm _ _
    rw [hcongr, binary_decomp_sum, Nat.mod_eq_of_lt hq_lt]

/-- Evaluates `mulS1 q k v j` for interior columns `j + 1 < k`: equals `2 * v j - v (j + 1)`. -/
theorem mulS1_interior (q k : Nat) (v : Fin k → Int) (j : Fin k) (hj : j.val + 1 < k) :
    mulS1 q k v j = 2 * v j - v ⟨j.val + 1, hj⟩ := by
  unfold mulS1
  have hgen : ∀ (m : Nat) (hm : m ≤ k),
      sumInt m (fun t => v ⟨t.val, by omega⟩ * S1Entry q k ⟨t.val, by omega⟩ j) =
        (if j.val < m then 2 * v j else 0) +
        (if j.val + 1 < m then -v ⟨j.val + 1, hj⟩ else 0) := by
    intro m hm
    induction m with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt, Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      simp only [S1Entry, hj, ↓reduceIte]
      by_cases h1 : m = j.val
      · subst h1
        have hlt1 : ¬(j.val < j.val) := by omega
        have hlt2 : j.val < j.val + 1 := by omega
        have hlt3 : ¬(j.val + 1 < j.val) := by omega
        have hlt4 : ¬(j.val + 1 < j.val + 1) := by omega
        simp only [hlt1, hlt2, hlt3, hlt4, ↓reduceIte]
        have hfeq : (⟨j.val, hm⟩ : Fin k) = j := Fin.ext rfl
        rw [hfeq]
        omega
      · by_cases h2 : m = j.val + 1
        · subst h2
          have hlt1 : j.val < j.val + 1 := by omega
          have hlt2 : j.val < j.val + 1 + 1 := by omega
          have hlt3 : ¬(j.val + 1 < j.val + 1) := by omega
          have hlt4 : j.val + 1 < j.val + 1 + 1 := by omega
          have hne : j.val + 1 ≠ j.val := by omega
          simp only [hlt1, hlt2, hlt3, hlt4, hne, ↓reduceIte]
          omega
        · have hlt1 : (j.val < m) ↔ (j.val < m + 1) := by omega
          have hlt2 : (j.val + 1 < m) ↔ (j.val + 1 < m + 1) := by omega
          simp only [h1, h2, ↓reduceIte, hlt1, hlt2]
          omega
  have hres := hgen k (Nat.le_refl k)
  have hj1 : j.val < k := j.isLt
  simp only [hj1, hj, ↓reduceIte] at hres
  have hcongr : sumInt k (fun t => v t * S1Entry q k t j) =
      sumInt k (fun t => v ⟨t.val, by omega⟩ * S1Entry q k ⟨t.val, by omega⟩ j) := by
    apply sumInt_congr; intro t; rfl
  rw [hcongr, hres]
  omega

/-- Evaluates `mulS1 q k v` at the last column `j = k - 1`. -/
theorem mulS1_last (q k : Nat) (v : Fin k → Int) (j : Fin k) (hj : ¬(j.val + 1 < k)) :
    mulS1 q k v j = sumInt k (fun t => v t * lastCol q k t.val) := by
  unfold mulS1
  apply sumInt_congr
  intro t
  simp [S1Entry, hj]

/-- **Lemma 2.2 (1):** `g^T * S_1 == 0 (mod q)` for every integer modulus `q >= 2`
    and every column `j < k`. -/
theorem gadget_kernel_mod_q (q k : Nat) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k) (j : Fin k) :
    mulS1 q k (fun t => gEntry t.val) j % (q : Int) = 0 := by
  by_cases hj : j.val + 1 < k
  · rw [mulS1_interior q k _ j hj]
    simp only [gEntry]
    have h2 : 2 * ((2 ^ j.val : Nat) : Int) - ((2 ^ (j.val + 1) : Nat) : Int) = 0 := by
      have : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [h2]
    simp
  · rw [mulS1_last q k _ j hj, gadget_dot_lastCol q k hk hq_le]
    simp

/-- **Lemma 2.2 (3a):** Entrywise infinity norm `||S_1||_inf <= 2`. -/
theorem S1_entry_norm_le_two (q k : Nat) (t j : Fin k) :
    (S1Entry q k t j).natAbs ≤ 2 := by
  unfold S1Entry lastCol
  split
  · split
    · decide
    · split <;> decide
  · split
    · split <;> decide
    · have hm : (q / 2 ^ t.val) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega

/-- **Lemma 2.2 (3b):** Every column `j` of `S_1` has L1-norm at most `k + 1`. -/
theorem S1_col_l1_le (q k : Nat) (hk : k ≥ 1) (j : Fin k) :
    sumNat k (fun t => (S1Entry q k t j).natAbs) ≤ k + 1 := by
  by_cases hj : j.val + 1 < k
  · -- Interior column has exactly one 2 and one -1 => L1-norm = 3 <= k + 1 (since k >= 2 here)
    have hk2 : k ≥ 2 := by omega
    have hgen : ∀ (m : Nat) (hm : m ≤ k),
        sumNat m (fun t => (S1Entry q k ⟨t.val, by omega⟩ j).natAbs) =
          (if j.val < m then 2 else 0) + (if j.val + 1 < m then 1 else 0) := by
      intro m hm
      induction m with
      | zero => simp [sumNat]
      | succ m ih =>
        simp only [sumNat, Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        simp only [S1Entry, hj, ↓reduceIte]
        by_cases h1 : m = j.val
        · simp only [h1, ↓reduceIte]
          have hlt1' : ¬(j.val < j.val) := by omega
          have hlt2' : j.val < j.val + 1 := by omega
          have hlt3' : ¬(j.val + 1 < j.val) := by omega
          have hlt4' : ¬(j.val + 1 < j.val + 1) := by omega
          simp [hlt1', hlt2', hlt3', hlt4']
        · by_cases h2 : m = j.val + 1
          · simp only [h2, ↓reduceIte]
            have hlt1' : j.val < j.val + 1 := by omega
            have hlt2' : j.val < j.val + 1 + 1 := by omega
            have hlt3' : ¬(j.val + 1 < j.val + 1) := by omega
            have hlt4' : j.val + 1 < j.val + 1 + 1 := by omega
            simp [hlt1', hlt2', hlt3', hlt4']
          · have hlt1 : (j.val < m) ↔ (j.val < m + 1) := by omega
            have hlt2 : (j.val + 1 < m) ↔ (j.val + 1 < m + 1) := by omega
            simp [h1, h2, hlt1, hlt2]
    have hres := hgen k (Nat.le_refl k)
    have hj1 : j.val < k := j.isLt
    simp only [hj1, hj, ↓reduceIte] at hres
    have hcongr : sumNat k (fun t => (S1Entry q k t j).natAbs) =
        sumNat k (fun t => (S1Entry q k ⟨t.val, by omega⟩ j).natAbs) := rfl
    rw [hcongr, hres]
    omega
  · -- Last column: either L1-norm = 2 (q = 2^k) or sum of k bits <= k
    by_cases hpow : q = 2 ^ k
    · have hgen : ∀ (m : Nat) (hm : m ≤ k),
          sumNat m (fun t => (S1Entry q k ⟨t.val, by omega⟩ j).natAbs) =
            if m = k then 2 else 0 := by
        intro m hm
        induction m with
        | zero => simp [sumNat]; omega
        | succ m ih =>
          simp only [sumNat, Fin.val_castSucc, Fin.val_last]
          have ih' := ih (by omega)
          have hne : m ≠ k := by omega
          simp [hne] at ih'
          rw [ih']
          simp only [S1Entry, hj, ↓reduceIte, lastCol, hpow]
          by_cases hmk : m + 1 = k <;> simp [hmk]
      have hres := hgen k (Nat.le_refl k)
      simp only [↓reduceIte] at hres
      have hcongr : sumNat k (fun t => (S1Entry q k t j).natAbs) =
          sumNat k (fun t => (S1Entry q k ⟨t.val, by omega⟩ j).natAbs) := rfl
      rw [hcongr, hres]
      omega
    · have hle : sumNat k (fun t => (S1Entry q k t j).natAbs) ≤ sumNat k (fun _ => 1) := by
        apply sumNat_le_of_le
        intro t
        simp only [S1Entry, hj, ↓reduceIte, lastCol, hpow]
        have hm : (q / 2 ^ t.val) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      rw [sumNat_const] at hle
      omega

/-- Exact upper bound on `|(e^T * S_1)_j|` in terms of `||e||_inf` and `k + 1`. -/
theorem mulS1_abs_le (q k : Nat) (hk : k ≥ 1) (e : Fin k → Int) (B : Nat)
    (he : ∀ t, (e t).natAbs ≤ B) (j : Fin k) :
    (mulS1 q k e j).natAbs ≤ (k + 1) * B := by
  unfold mulS1
  have h1 := sumInt_natAbs_le k (fun t => e t * S1Entry q k t j)
  have h2 : sumNat k (fun t => (e t * S1Entry q k t j).natAbs) ≤
      sumNat k (fun t => B * (S1Entry q k t j).natAbs) := by
    apply sumNat_le_of_le
    intro t
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (he t)
  have h3 : ∀ (m : Nat) (f : Fin m → Nat), sumNat m (fun i => B * f i) = B * sumNat m f := by
    intro m f
    induction m with
    | zero => simp [sumNat]
    | succ m ih => simp [sumNat, ih, Nat.mul_add]
  have h4 := S1_col_l1_le q k hk j
  calc (sumInt k (fun t => e t * S1Entry q k t j)).natAbs
      ≤ sumNat k (fun t => (e t * S1Entry q k t j).natAbs) := h1
    _ ≤ sumNat k (fun t => B * (S1Entry q k t j).natAbs) := h2
    _ = B * sumNat k (fun t => (S1Entry q k t j).natAbs) := h3 k _
    _ ≤ B * (k + 1) := Nat.mul_le_mul_left B h4
    _ = (k + 1) * B := Nat.mul_comm B (k + 1)

/-! ### Closed-Form O(k) Integer Left-Inverse of S_1 -/

/-- Exact closed-form O(k) integer recovery numerator for coordinate 0:
    `w_{k-1} + ∑_{j=0}^{k-2} floor(q / 2^(j+1)) * w_j`. -/
def recoverE0Num (q k : Nat) (hk : k ≥ 1) (w : Fin k → Int) : Int :=
  w ⟨k - 1, by omega⟩ +
    sumInt (k - 1) (fun j => ((q / 2 ^ (j.val + 1) : Nat) : Int) * w ⟨j.val, by omega⟩)

/-- Telescoping identity: for any `v : Fin k → Int`,
    `v_t = 2^t * v_0 - ∑_{j < t} 2^(t - 1 - j) * (2 * v_j - v_{j+1})`. -/
theorem telescope_v (q k : Nat) (v : Fin k → Int) :
    ∀ (t : Nat) (ht : t < k),
      v ⟨t, ht⟩ = (2 ^ t : Nat) * v ⟨0, by omega⟩ -
        sumInt t (fun j => (2 ^ (t - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) := by
  intro t
  induction t with
  | zero =>
    intro ht
    simp [sumInt]
  | succ t ih =>
    intro ht
    have ht' : t < k := by omega
    have hmul := mulS1_interior q k v ⟨t, ht'⟩ ht
    have ih' := ih ht'
    -- Rearrange sumInt (t + 1) using 2^(t - j) = 2 * 2^(t - 1 - j) for j < t
    have hsum : sumInt (t + 1) (fun j => (2 ^ (t - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) =
        2 * sumInt t (fun j => (2 ^ (t - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) +
          mulS1 q k v ⟨t, ht'⟩ := by
      simp only [sumInt, Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.pow_zero]
      have hone : ((1 : Nat) : Int) * mulS1 q k v ⟨t, ht'⟩ = mulS1 q k v ⟨t, ht'⟩ := Int.one_mul _
      rw [hone]
      congr 1
      rw [← sumInt_mul_left]
      apply sumInt_congr
      intro j
      have hsub : t - j.val = (t - 1 - j.val) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      have : ((2 ^ (t - 1 - j.val) * 2 : Nat) : Int) = 2 * ((2 ^ (t - 1 - j.val) : Nat) : Int) := by
        omega
      rw [this, Int.mul_assoc]
    have hsub2 : t + 1 - 1 = t := by omega
    have hcongr_t : sumInt (t + 1) (fun j => (2 ^ (t + 1 - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) =
        sumInt (t + 1) (fun j => (2 ^ (t - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) := by
      apply sumInt_congr; intro j; simp [hsub2]
    have hpow : ((2 ^ (t + 1) : Nat) : Int) = 2 * ((2 ^ t : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    have hstep : 2 * v ⟨t, ht'⟩ =
        2 * (((2 ^ t : Nat) : Int) * v ⟨0, by omega⟩) -
        2 * sumInt t (fun j => (2 ^ (t - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) := by
      rw [ih', Int.mul_sub]
    calc v ⟨t + 1, ht⟩
        = 2 * v ⟨t, ht'⟩ - mulS1 q k v ⟨t, ht'⟩ := by dsimp at hmul; omega
      _ = (2 * (((2 ^ t : Nat) : Int) * v ⟨0, by omega⟩) -
            2 * sumInt t (fun j => (2 ^ (t - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩)) -
            mulS1 q k v ⟨t, ht'⟩ := by rw [hstep]
      _ = ((2 ^ (t + 1) : Nat) : Int) * v ⟨0, by omega⟩ -
            (2 * sumInt t (fun j => (2 ^ (t - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) +
              mulS1 q k v ⟨t, ht'⟩) := by rw [hpow, Int.mul_assoc]; omega
      _ = ((2 ^ (t + 1) : Nat) : Int) * v ⟨0, by omega⟩ -
            sumInt (t + 1) (fun j => (2 ^ (t - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) := by rw [← hsum]
      _ = ((2 ^ (t + 1) : Nat) : Int) * v ⟨0, by omega⟩ -
            sumInt (t + 1) (fun j => (2 ^ (t + 1 - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) := by rw [← hcongr_t]

/-- Double-sum coefficient identity for the closed-form integer inverse:
    `∑_{t = j+1}^{k-1} lastCol(q, k, t) * 2^(t - 1 - j) = floor(q / 2^(j+1))`. -/
theorem lastCol_tail_sum (q k : Nat) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k) (j : Nat) (hj : j + 1 < k) :
    sumInt k (fun t =>
      if j < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j) : Nat) else 0) =
      ((q / 2 ^ (j + 1) : Nat) : Int) := by
  -- Multiply both sides by 2^(j+1) and compare with gadget_dot_lastCol!
  have hmul_eq :
      ((2 ^ (j + 1) : Nat) : Int) *
        sumInt k (fun t => if j < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j) : Nat) else 0) +
      sumInt (j + 1) (fun t => gEntry t.val * lastCol q k t.val) =
      sumInt k (fun t => gEntry t.val * lastCol q k t.val) := by
    rw [← sumInt_mul_left]
    -- Split sumInt k into t < j+1 and t >= j+1 by induction on m from j+1 to k
    have hgen : ∀ (m : Nat) (hm1 : j + 1 ≤ m) (hm2 : m ≤ k),
        sumInt m (fun t =>
          ((2 ^ (j + 1) : Nat) : Int) *
            (if j < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j) : Nat) else 0)) +
        sumInt (j + 1) (fun t => gEntry t.val * lastCol q k t.val) =
        sumInt m (fun t => gEntry t.val * lastCol q k t.val) := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hmeq : m = j
        · subst hmeq
          have hzero : sumInt (m + 1) (fun t =>
              ((2 ^ (m + 1) : Nat) : Int) *
                (if m < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - m) : Nat) else 0)) = 0 := by
            have hz : sumInt (m + 1) (fun t =>
                ((2 ^ (m + 1) : Nat) : Int) *
                  (if m < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - m) : Nat) else 0)) =
                sumInt (m + 1) (fun _ => 0) := by
              apply sumInt_congr
              intro t
              have hnot : ¬(m < t.val) := by omega
              simp [hnot]
            rw [hz, sumInt_zero]
          rw [hzero, Int.zero_add]
        · have hm1' : j + 1 ≤ m := by omega
          simp only [sumInt, Fin.val_castSucc, Fin.val_last]
          have hgt : j < m := by omega
          simp only [hgt, ↓reduceIte]
          have ih' := ih hm1' (by omega)
          have hpow : ((2 ^ (j + 1) : Nat) : Int) * (lastCol q k m * (2 ^ (m - 1 - j) : Nat)) =
              gEntry m * lastCol q k m := by
            simp only [gEntry]
            have hexp : 2 ^ (j + 1) * 2 ^ (m - 1 - j) = 2 ^ m := by
              rw [← Nat.pow_add]
              congr 1; omega
            have hcast : ((2 ^ (j + 1) : Nat) : Int) * ((2 ^ (m - 1 - j) : Nat) : Int) =
                ((2 ^ m : Nat) : Int) := by
              rw [← Int.natCast_mul, hexp]
            calc ((2 ^ (j + 1) : Nat) : Int) * (lastCol q k m * ((2 ^ (m - 1 - j) : Nat) : Int))
                = (((2 ^ (j + 1) : Nat) : Int) * ((2 ^ (m - 1 - j) : Nat) : Int)) * lastCol q k m := by
                    rw [Int.mul_comm (lastCol q k m), ← Int.mul_assoc]
              _ = ((2 ^ m : Nat) : Int) * lastCol q k m := by rw [hcast]
          rw [hpow]
          have hsum_j : sumInt j (fun i => gEntry i.val * lastCol q k i.val) + gEntry j * lastCol q k j =
              sumInt (j + 1) (fun t => gEntry t.val * lastCol q k t.val) := rfl
          rw [hsum_j]
          omega
    exact hgen k (by omega) (Nat.le_refl k)
  rw [gadget_dot_lastCol q k hk hq_le] at hmul_eq
  -- Evaluate the low sum ∑_{t < j+1} gEntry t * lastCol q k t = q % 2^(j+1)
  have hlow : sumInt (j + 1) (fun t => gEntry t.val * lastCol q k t.val) =
      ((q % 2 ^ (j + 1) : Nat) : Int) := by
    by_cases hpow : q = 2 ^ k
    · -- Power-of-2: lastCol is 0 for all t < j + 1 < k, and 2^k % 2^(j+1) = 0
      have hzero : sumInt (j + 1) (fun t => gEntry t.val * lastCol q k t.val) = 0 := by
        rw [← sumInt_zero (j + 1)]
        apply sumInt_congr
        intro t
        have hne : t.val + 1 ≠ k := by omega
        simp [lastCol, hpow, hne]
      rw [hzero, hpow]
      have hdiv : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      have hmod0 : 2 ^ k % 2 ^ (j + 1) = 0 := Nat.mod_eq_zero_of_dvd hdiv
      simp [hmod0]
    · have hcongr : sumInt (j + 1) (fun t => gEntry t.val * lastCol q k t.val) =
          sumInt (j + 1) (fun t => (((q / 2 ^ t.val) % 2 : Nat) : Int) * (2 ^ t.val : Nat)) := by
        apply sumInt_congr
        intro t
        simp only [lastCol, hpow, ↓reduceIte, gEntry]
        exact Int.mul_comm _ _
      rw [hcongr, binary_decomp_sum]
  rw [hlow] at hmul_eq
  have hdivmod : (q : Int) = ((2 ^ (j + 1) : Nat) : Int) * ((q / 2 ^ (j + 1) : Nat) : Int) +
      ((q % 2 ^ (j + 1) : Nat) : Int) := by
    have h := Nat.div_add_mod q (2 ^ (j + 1))
    omega
  have hpos : ((2 ^ (j + 1) : Nat) : Int) ≠ 0 := by
    have := Nat.two_pow_pos (j + 1); omega
  have heq : ((2 ^ (j + 1) : Nat) : Int) *
      sumInt k (fun t => if j < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j) : Nat) else 0) =
      ((2 ^ (j + 1) : Nat) : Int) * ((q / 2 ^ (j + 1) : Nat) : Int) := by omega
  exact Int.eq_of_mul_eq_mul_left hpos heq

/-- **Main Closed-Form Integer Inverse Theorem (Enhancement to Lemma 2.2 & Theorem 4.4):**
    For EVERY integer `q >= 2`, `k >= 1` (`q <= 2^k`), and EVERY vector `v : Fin k → Int`,
    `recoverE0Num q k (mulS1 q k v) = q * v 0` identically over `Z`! -/
theorem recoverE0Num_mulS1 (q k : Nat) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k) (v : Fin k → Int) :
    recoverE0Num q k hk (mulS1 q k v) = (q : Int) * v ⟨0, hk⟩ := by
  unfold recoverE0Num
  have hlast_not : ¬((k - 1) + 1 < k) := by omega
  rw [mulS1_last q k v ⟨k - 1, by omega⟩ hlast_not]
  -- Substitute telescope_v into every term v t of the last-column dot product
  have hsub : sumInt k (fun t => v t * lastCol q k t.val) =
      sumInt k (fun t => (gEntry t.val * lastCol q k t.val) * v ⟨0, hk⟩) -
      sumInt k (fun t =>
        sumInt t.val (fun j =>
          (lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat)) * mulS1 q k v ⟨j.val, by omega⟩)) := by
    have h1 : sumInt k (fun t => v t * lastCol q k t.val) =
        sumInt k (fun t =>
          (gEntry t.val * lastCol q k t.val) * v ⟨0, hk⟩ +
          -(sumInt t.val (fun j =>
            (lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat)) * mulS1 q k v ⟨j.val, by omega⟩))) := by
      apply sumInt_congr
      intro t
      have ht := telescope_v q k v t.val t.isLt
      rw [ht]
      simp only [gEntry]
      rw [Int.sub_mul]
      have hmul_r : sumInt t.val (fun j => (2 ^ (t.val - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) *
          lastCol q k t.val =
          sumInt t.val (fun j =>
            (lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat)) * mulS1 q k v ⟨j.val, by omega⟩) := by
        rw [Int.mul_comm, ← sumInt_mul_left]
        apply sumInt_congr
        intro j
        rw [Int.mul_assoc]
      rw [hmul_r]
      have hcomm : ((2 ^ t.val : Nat) : Int) * v ⟨0, hk⟩ * lastCol q k t.val =
          (((2 ^ t.val : Nat) : Int) * lastCol q k t.val) * v ⟨0, hk⟩ := by
        rw [Int.mul_right_comm]
      rw [hcomm]
      omega
    rw [h1, sumInt_add]
    have hneg : ∀ (n : Nat) (f : Fin n → Int), sumInt n (fun i => -(f i)) = -(sumInt n f) := by
      intro n f
      induction n with
      | zero => simp [sumInt]
      | succ n ih => simp [sumInt, ih]; omega
    rw [hneg]
    omega
  -- Pull v 0 out of the first sum and evaluate via gadget_dot_lastCol
  have hfirst : sumInt k (fun t => (gEntry t.val * lastCol q k t.val) * v ⟨0, hk⟩) =
      (q : Int) * v ⟨0, hk⟩ := by
    have hcomm : sumInt k (fun t => (gEntry t.val * lastCol q k t.val) * v ⟨0, hk⟩) =
        v ⟨0, hk⟩ * sumInt k (fun t => gEntry t.val * lastCol q k t.val) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro t; exact Int.mul_comm _ _
    rw [hcomm, gadget_dot_lastCol q k hk hq_le, Int.mul_comm]
  -- Swap the order of summation in the double sum (0 <= j < t < k)
  have hswap : sumInt k (fun t =>
      sumInt t.val (fun j =>
        (lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat)) * mulS1 q k v ⟨j.val, by omega⟩)) =
      sumInt (k - 1) (fun j =>
        ((q / 2 ^ (j.val + 1) : Nat) : Int) * mulS1 q k v ⟨j.val, by omega⟩) := by
    -- Rewrite inner sum over j < t as sum over j < k-1 with indicator (j < t)
    have hpad : ∀ (t : Fin k),
        sumInt t.val (fun j =>
          (lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat)) * mulS1 q k v ⟨j.val, by omega⟩) =
        sumInt (k - 1) (fun j =>
          (if j.val < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat) else 0) *
            mulS1 q k v ⟨j.val, by omega⟩) := by
      intro t
      -- Prove via induction on m >= t.val up to k - 1 that padding zeros adds nothing!
      have hpad_step : ∀ (m : Nat) (hm1 : t.val ≤ m) (hm2 : m ≤ k - 1),
          sumInt m (fun j =>
            (if j.val < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat) else 0) *
              mulS1 q k v ⟨j.val, by omega⟩) =
          sumInt t.val (fun j =>
            (lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat)) *
              mulS1 q k v ⟨j.val, by omega⟩) := by
        intro m hm1 hm2
        induction m with
        | zero =>
          cases t with
          | mk tv htv =>
            dsimp at hm1
            have ht0 : tv = 0 := by omega
            subst ht0
            rfl
        | succ m ih =>
          by_cases hteq : m + 1 = t.val
          · -- Exactly m + 1 = t.val: every j < t.val has indicator true!
            have hconv : ∀ (a : Nat) (ha : a = t.val) (ha' : a ≤ k - 1),
                sumInt a (fun j =>
                  (if j.val < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat) else 0) *
                    mulS1 q k v ⟨j.val, by omega⟩) =
                sumInt t.val (fun j =>
                  (lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat)) *
                    mulS1 q k v ⟨j.val, by omega⟩) := by
              intro a ha ha'
              subst ha
              apply sumInt_congr
              intro j
              simp [j.isLt]
            exact hconv (m + 1) hteq hm2
          · simp only [sumInt, Fin.val_castSucc, Fin.val_last]
            have hnot : ¬(m < t.val) := by omega
            simp only [hnot, ↓reduceIte, Int.zero_mul, Int.add_zero]
            exact ih (by omega) (by omega)
      exact (hpad_step (k - 1) (by omega) (Nat.le_refl _)).symm
    have hcongr1 : sumInt k (fun t =>
        sumInt t.val (fun j =>
          (lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat)) * mulS1 q k v ⟨j.val, by omega⟩)) =
        sumInt k (fun t =>
          sumInt (k - 1) (fun j =>
            (if j.val < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat) else 0) *
              mulS1 q k v ⟨j.val, by omega⟩)) := by
      apply sumInt_congr; intro t; exact hpad t
    rw [hcongr1]
    -- Exchange finite sums ∑_{t < k} ∑_{j < k-1} = ∑_{j < k-1} ∑_{t < k}
    have hexch : ∀ (a b : Nat) (F : Fin a → Fin b → Int),
        sumInt a (fun t => sumInt b (fun j => F t j)) =
        sumInt b (fun j => sumInt a (fun t => F t j)) := by
      intro a b F
      induction a with
      | zero => simp [sumInt, sumInt_zero]
      | succ a ih =>
        simp only [sumInt]
        rw [ih (fun t j => F t.castSucc j), ← sumInt_add]
    rw [hexch]
    apply sumInt_congr
    intro j
    have hpull : sumInt k (fun t =>
        (if j.val < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat) else 0) *
          mulS1 q k v ⟨j.val, by omega⟩) =
        mulS1 q k v ⟨j.val, by omega⟩ *
          sumInt k (fun t => if j.val < t.val then lastCol q k t.val * (2 ^ (t.val - 1 - j.val) : Nat) else 0) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro t; exact Int.mul_comm _ _
    rw [hpull, lastCol_tail_sum q k hk hq_le j.val (by omega), Int.mul_comm]
  rw [hsub, hfirst, hswap]
  omega

/-- **Lemma 2.2 (2) — Left-Kernel Triviality of `S_1` over `Z` (hence Full Rank over `Q`):**
    If `v^T * S_1 = 0` over `Z`, then `v = 0` identically (for every modulus `q >= 2`). -/
theorem mulS1_injective (q k : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k)
    (v : Fin k → Int) (hzero : ∀ j, mulS1 q k v j = 0) :
    ∀ t, v t = 0 := by
  have hv0 : v ⟨0, hk⟩ = 0 := by
    have hrec := recoverE0Num_mulS1 q k hk hq_le v
    have hnum0 : recoverE0Num q k hk (mulS1 q k v) = 0 := by
      unfold recoverE0Num
      rw [hzero ⟨k - 1, by omega⟩, Int.zero_add]
      rw [← sumInt_zero (k - 1)]
      apply sumInt_congr
      intro j
      rw [hzero ⟨j.val, by omega⟩, Int.mul_zero]
    rw [hnum0] at hrec
    have hq0 : (q : Int) ≠ 0 := by omega
    have hmul0 : (q : Int) * v ⟨0, hk⟩ = (q : Int) * 0 := by rw [Int.mul_zero]; exact hrec.symm
    exact Int.eq_of_mul_eq_mul_left hq0 hmul0
  intro t
  have htel := telescope_v q k v t.val t.isLt
  rw [hv0, Int.mul_zero] at htel
  have hsum0 : sumInt t.val (fun j => (2 ^ (t.val - 1 - j.val) : Nat) * mulS1 q k v ⟨j.val, by omega⟩) = 0 := by
    rw [← sumInt_zero t.val]
    apply sumInt_congr
    intro j
    rw [hzero ⟨j.val, by omega⟩, Int.mul_zero]
  rw [hsum0] at htel
  exact htel

/-! ### Theorem 4.4 Part 1: Exact 3-Line Direct Secret Recovery for All Moduli q >= 2 -/

/-- Centered representative `center_q(x) ∈ (-q/2, q/2]`. -/
def centerQ (q : Nat) (x : Int) : Int :=
  let r := x % (q : Int)
  if 2 * r > (q : Int) then r - (q : Int) else r

/-- If `2 * |a| < q`, then `centerQ q a = a` over `Z` without wrap-around. -/
theorem centerQ_eq_self (q : Nat) (a : Int) (ha : 2 * a.natAbs < q) :
    centerQ q a = a := by
  unfold centerQ
  have hqpos : (q : Int) > 0 := by omega
  by_cases hneg : a < 0
  · have ha_bound : -((q : Int)) < a ∧ a < 0 := by omega
    have hmod : a % (q : Int) = a + (q : Int) := by
      have h1 : (a + (q : Int)) % (q : Int) = a + (q : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (a + (q : Int)) % (q : Int) = a % (q : Int) := Int.add_emod_right a (q : Int)
      omega
    rw [hmod]
    have hgt : 2 * (a + (q : Int)) > (q : Int) := by omega
    simp [hgt]
  · have hmod : a % (q : Int) = a := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hngt : ¬(2 * a > (q : Int)) := by omega
    simp [hngt]

/-- Congruence invariance of `centerQ`: if `x % q = y % q`, then `centerQ q x = centerQ q y`. -/
theorem centerQ_of_emod_eq (q : Nat) (x y : Int) (h : x % (q : Int) = y % (q : Int)) :
    centerQ q x = centerQ q y := by
  unfold centerQ
  simp [h]

/-- **Theorem 4.4 (Part 1) — Direct Exact LWE Secret Recovery for EVERY Prime or Composite `q >= 2`:**
    Given `y_t ≡ s * 2^t + e_tilde_t (mod q)` for all `t < k` with projected error bound
    `2 * (k + 1) * ||e_tilde||_inf < q`, the closed-form 3-line algorithm:
      1. `w_j := center_q((y^T * S_1)_j)`,
      2. `e_hat_0 := recoverE0Num(w) / q` (exact integer division, zero remainder!),
      3. `s_hat := (y_0 - e_hat_0) mod q`
    recovers `e_hat_0 = e_tilde_0` and `s_hat = s mod q` **identically**! -/
theorem direct_lwe_secret_recovery
    (q k : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k)
    (s : Int) (y e_tilde : Fin k → Int) (B : Nat)
    (hy : ∀ t, y t % (q : Int) = (s * gEntry t.val + e_tilde t) % (q : Int))
    (he : ∀ t, (e_tilde t).natAbs ≤ B)
    (hnoise : 2 * (k + 1) * B < q) :
    let w : Fin k → Int := fun j => centerQ q (mulS1 q k y j)
    recoverE0Num q k hk w % (q : Int) = 0 ∧
    recoverE0Num q k hk w / (q : Int) = e_tilde ⟨0, hk⟩ ∧
    (y ⟨0, hk⟩ - recoverE0Num q k hk w / (q : Int)) % (q : Int) = s % (q : Int) := by
  -- Step 1: (y^T * S_1)_j ≡ (e_tilde^T * S_1)_j (mod q) because g^T * S_1 ≡ 0 (mod q)
  have hmod_step : ∀ j : Fin k, mulS1 q k y j % (q : Int) = mulS1 q k e_tilde j % (q : Int) := by
    intro j
    have hsum_mod : ∀ (n : Nat) (f g : Fin n → Int),
        (∀ i, f i % (q : Int) = g i % (q : Int)) →
        sumInt n f % (q : Int) = sumInt n g % (q : Int) := by
      intro n f g hfg
      induction n with
      | zero => simp [sumInt]
      | succ n ih =>
        simp only [sumInt]
        rw [Int.add_emod, ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hfg i.castSucc),
          hfg (Fin.last n), ← Int.add_emod]
    have h1 : mulS1 q k y j % (q : Int) =
        sumInt k (fun t => (s * gEntry t.val + e_tilde t) * S1Entry q k t j) % (q : Int) := by
      unfold mulS1
      apply hsum_mod
      intro t
      rw [Int.mul_emod, hy t, ← Int.mul_emod]
    have h2 : sumInt k (fun t => (s * gEntry t.val + e_tilde t) * S1Entry q k t j) =
        s * mulS1 q k (fun t => gEntry t.val) j + mulS1 q k e_tilde j := by
      unfold mulS1
      rw [← sumInt_mul_left, ← sumInt_add]
      apply sumInt_congr
      intro t
      rw [Int.add_mul, Int.mul_assoc]
    rw [h1, h2, Int.add_emod, Int.mul_emod, gadget_kernel_mod_q q k hk hq_le j]
    simp
  -- Step 2: |(e_tilde^T * S_1)_j| <= (k + 1) * B < q / 2 => centerQ recovers e_tilde^T * S_1 over Z!
  have hw_eq : ∀ j : Fin k, centerQ q (mulS1 q k y j) = mulS1 q k e_tilde j := by
    intro j
    rw [centerQ_of_emod_eq q _ _ (hmod_step j)]
    apply centerQ_eq_self
    have habs := mulS1_abs_le q k hk e_tilde B he j
    have hmul2 : 2 * (mulS1 q k e_tilde j).natAbs ≤ 2 * ((k + 1) * B) := Nat.mul_le_mul_left 2 habs
    have hassoc : 2 * ((k + 1) * B) = 2 * (k + 1) * B := (Nat.mul_assoc 2 (k + 1) B).symm
    omega
  -- Step 3: Apply closed-form integer inverse recoverE0Num_mulS1
  have hnum : recoverE0Num q k hk (fun j => centerQ q (mulS1 q k y j)) =
      (q : Int) * e_tilde ⟨0, hk⟩ := by
    have hfun : (fun j => centerQ q (mulS1 q k y j)) = mulS1 q k e_tilde := funext hw_eq
    rw [hfun]
    exact recoverE0Num_mulS1 q k hk hq_le e_tilde
  have hq0 : (q : Int) ≠ 0 := by omega
  have hrem : ((q : Int) * e_tilde ⟨0, hk⟩) % (q : Int) = 0 := Int.mul_emod_right _ _
  have hdiv : ((q : Int) * e_tilde ⟨0, hk⟩) / (q : Int) = e_tilde ⟨0, hk⟩ :=
    Int.mul_ediv_cancel_left _ hq0
  refine ⟨?_, ?_, ?_⟩
  · rw [hnum]; exact hrem
  · rw [hnum]; exact hdiv
  · rw [hnum, hdiv]
    have hy0 := hy ⟨0, hk⟩
    simp only [gEntry, Nat.pow_zero] at hy0
    have hy0' : y ⟨0, hk⟩ % (q : Int) = (s + e_tilde ⟨0, hk⟩) % (q : Int) := by
      simpa using hy0
    calc (y ⟨0, hk⟩ - e_tilde ⟨0, hk⟩) % (q : Int)
        = (y ⟨0, hk⟩ % (q : Int) - e_tilde ⟨0, hk⟩ % (q : Int)) % (q : Int) := Int.sub_emod _ _ _
      _ = ((s + e_tilde ⟨0, hk⟩) % (q : Int) - e_tilde ⟨0, hk⟩ % (q : Int)) % (q : Int) := by rw [hy0']
      _ = ((s + e_tilde ⟨0, hk⟩) - e_tilde ⟨0, hk⟩) % (q : Int) := (Int.sub_emod _ _ _).symm
      _ = s % (q : Int) := by simp

end HintedLattice.GadgetKernel
