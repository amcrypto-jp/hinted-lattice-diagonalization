/-
  HintedLattice/MatrixCommitment.lean

  Formal machine-checked proofs (pure Lean 4 Core, no external dependencies) of:
    1. Lemma 3.3 (Row Sparsity & Gadget Identity of Wee's Matrix J_{L_base}):
         - Every row of J_{L_base} has L1-norm <= kappaQ q k (1 if q = 2^k, k otherwise);
         - Algebraic relation (x^T (x) G_tight) * J_{L_base} == M * G_{L_base} (mod q)
           for the same weeJEntry formula and every M in [0, q)^{n x L_base}.
    2. Theorem 3.4 Part 1 & Theorem 4.1 (R/sigma-Independence):
         - Wee linear base identity Eq. (6) for arbitrary (W, R) and x in Z^{L_0};
         - Single doubling step and d-level recursive induction preserving
           C * V == M - B * Z (mod q) and ||Z_d||_inf <= 1 + d * kappaQ q k
           with no dependence on R or sigma.
    3. Theorem 3.6 & Theorem 4.4 Part 1 (Diagonalization, Full-Rank Kernel K, & Multi-Block LWE):
         - Self-referential cancellation C_F * V_C == G_tight * e_{s0} + G_tight * C * V_C + B * z_{s0}
           => B * Z_{F,C} == -G_tight (mod q);
         - Kernel matrix K = [I_K + Z_{F,C} * G_tight^{-1}(B) | -Z_{F,C} * S] satisfies
           B * K == 0 (mod q), left-kernel triviality over Z (hence full row rank over Q), and
           ||K||_inf <= 1 + max(n*k, k + 1) * ||Z_{F,C}||_inf;
         - Pre-projection multi-block (n >= 1, K >= 1) Theorem 4.4 Part 1 LWE
           secret recovery for every prime or composite q >= 2.
-/

import HintedLattice.GadgetKernel

namespace HintedLattice.MatrixCommitment

open HintedLattice.GadgetKernel

/-- Integer matrix `Mat a b` of dimensions `a × b`. -/
abbrev Mat (a b : Nat) := Fin a → Fin b → Int

def matMul {a b c : Nat} (A : Mat a b) (B : Mat b c) : Mat a c :=
  fun i j => sumInt b (fun r => A i r * B r j)

def matAdd {a b : Nat} (A B : Mat a b) : Mat a b :=
  fun i j => A i j + B i j

def matSub {a b : Nat} (A B : Mat a b) : Mat a b :=
  fun i j => A i j - B i j

def matNeg {a b : Nat} (A : Mat a b) : Mat a b :=
  fun i j => -(A i j)

def matId (n : Nat) : Mat n n :=
  fun i j => if i = j then 1 else 0

def matModEq {a b : Nat} (q : Nat) (A B : Mat a b) : Prop :=
  ∀ i j, A i j % (q : Int) = B i j % (q : Int)

def matInfNormLe {a b : Nat} (A : Mat a b) (B : Nat) : Prop :=
  ∀ i j, (A i j).natAbs ≤ B

def matRowL1Le {a b : Nat} (A : Mat a b) (B : Nat) : Prop :=
  ∀ i, sumNat b (fun j => (A i j).natAbs) ≤ B

def matColL1Le {a b : Nat} (A : Mat a b) (B : Nat) : Prop :=
  ∀ j, sumNat a (fun i => (A i j).natAbs) ≤ B

def matBinary {a b : Nat} (X : Mat a b) : Prop :=
  ∀ i j, X i j = 0 ∨ X i j = 1

/-! ### Core Matrix Algebra Lemmas over Z and Z_q -/

theorem sumInt_mod_congr (n q : Nat) (f g : Fin n → Int)
    (h : ∀ i, f i % (q : Int) = g i % (q : Int)) :
    sumInt n f % (q : Int) = sumInt n g % (q : Int) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    rw [Int.add_emod, ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
      h (Fin.last n), ← Int.add_emod]

theorem sumInt_swap (a b : Nat) (F : Fin a → Fin b → Int) :
    sumInt a (fun i => sumInt b (fun j => F i j)) =
      sumInt b (fun j => sumInt a (fun i => F i j)) := by
  induction a with
  | zero => simp [sumInt, sumInt_zero]
  | succ a ih =>
    simp only [sumInt]
    rw [ih (fun i j => F i.castSucc j), ← sumInt_add]

theorem matMul_assoc {a b c d : Nat} (A : Mat a b) (B : Mat b c) (C : Mat c d) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : sumInt c (fun s => sumInt b (fun r => A i r * B r s) * C s j) =
      sumInt c (fun s => sumInt b (fun r => (A i r * B r s) * C s j)) := by
    apply sumInt_congr; intro s
    rw [Int.mul_comm, ← sumInt_mul_left]
    apply sumInt_congr; intro r; exact Int.mul_comm _ _
  have h2 : sumInt b (fun r => A i r * sumInt c (fun s => B r s * C s j)) =
      sumInt b (fun r => sumInt c (fun s => (A i r * B r s) * C s j)) := by
    apply sumInt_congr; intro r
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro s; exact (Int.mul_assoc _ _ _).symm
  rw [h1, h2, sumInt_swap]

theorem matMul_add_left {a b c : Nat} (A : Mat a b) (B C : Mat b c) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matAdd
  rw [← sumInt_add]
  apply sumInt_congr; intro r; exact Int.mul_add _ _ _

theorem sumNat_eq_cast {a b : Nat} (h : a = b) (f : Nat → Nat) :
    sumNat a (fun i => f i.val) = sumNat b (fun i => f i.val) := by
  subst h; rfl

theorem sumInt_eq_cast {a b : Nat} (h : a = b) (f : Nat → Int) :
    sumInt a (fun i => f i.val) = sumInt b (fun i => f i.val) := by
  subst h; rfl

theorem matMul_sub_left {a b c : Nat} (A : Mat a b) (B C : Mat b c) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  change sumInt b (fun r => A i r * (B r j - C r j)) =
      sumInt b (fun r => A i r * B r j) - sumInt b (fun r => A i r * C r j)
  have hneg : ∀ (n : Nat) (f : Fin n → Int), sumInt n (fun r => -(f r)) = -(sumInt n f) := by
    intro n f; induction n with
    | zero => simp [sumInt]
    | succ n ih => simp [sumInt, ih]; omega
  have h1 : sumInt b (fun r => A i r * (B r j - C r j)) =
      sumInt b (fun r => A i r * B r j + -(A i r * C r j)) := by
    apply sumInt_congr; intro r; rw [Int.mul_sub]; omega
  rw [h1, sumInt_add, hneg]; omega

theorem matMul_add_right {a b c : Nat} (A B : Mat a b) (C : Mat b c) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matAdd
  rw [← sumInt_add]
  apply sumInt_congr; intro r; exact Int.add_mul _ _ _

theorem matMul_mod_left {a b c : Nat} (q : Nat) (A A' : Mat a b) (B : Mat b c)
    (h : matModEq q A A') : matModEq q (matMul A B) (matMul A' B) := by
  intro i j
  unfold matMul
  apply sumInt_mod_congr
  intro r
  rw [Int.mul_emod, h i r, ← Int.mul_emod]

theorem matMul_mod_right {a b c : Nat} (q : Nat) (A : Mat a b) (B B' : Mat b c)
    (h : matModEq q B B') : matModEq q (matMul A B) (matMul A B') := by
  intro i j
  unfold matMul
  apply sumInt_mod_congr
  intro r
  rw [Int.mul_emod, h r j, ← Int.mul_emod]

/-- **Norm Product Bound (Row L1 × Binary):**
    If every row of `A` has L1-norm `<= kappa` and `X` is binary (`0` or `1`),
    then `||A * X||_inf <= kappa` strictly over `Z`! -/
theorem matMul_rowL1_binary_bound {a b c : Nat} (A : Mat a b) (X : Mat b c) (kappa : Nat)
    (hA : matRowL1Le A kappa) (hX : matBinary X) :
    matInfNormLe (matMul A X) kappa := by
  intro i j
  unfold matMul
  calc (sumInt b (fun r => A i r * X r j)).natAbs
      ≤ sumNat b (fun r => (A i r * X r j).natAbs) := sumInt_natAbs_le b _
    _ ≤ sumNat b (fun r => (A i r).natAbs) := by
        apply sumNat_le_of_le
        intro r
        rw [Int.natAbs_mul]
        rcases hX r j with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
    _ ≤ kappa := hA i

/-- **Norm Product Bound (InfNorm × Col L1):**
    If `||A||_inf <= B_A` and every column of `C` has L1-norm `<= B_C`,
    then `||A * C||_inf <= B_A * B_C` strictly over `Z`! -/
theorem matMul_inf_colL1_bound {a b c : Nat} (A : Mat a b) (C : Mat b c) (B_A B_C : Nat)
    (hA : matInfNormLe A B_A) (hC : matColL1Le C B_C) :
    matInfNormLe (matMul A C) (B_A * B_C) := by
  intro i j
  unfold matMul
  have hpull : ∀ (m : Nat) (f : Fin m → Nat), sumNat m (fun r => B_A * f r) = B_A * sumNat m f := by
    intro m f; induction m with
    | zero => simp [sumNat]
    | succ m ih => simp [sumNat, ih, Nat.mul_add]
  calc (sumInt b (fun r => A i r * C r j)).natAbs
      ≤ sumNat b (fun r => (A i r * C r j).natAbs) := sumInt_natAbs_le b _
    _ ≤ sumNat b (fun r => B_A * (C r j).natAbs) := by
        apply sumNat_le_of_le
        intro r
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (hA i r)
    _ = B_A * sumNat b (fun r => (C r j).natAbs) := hpull b _
    _ ≤ B_A * B_C := Nat.mul_le_mul_left B_A (hC j)

/-! ### 1. Lemma 3.3: Tight Row Sparsity of Wee's Gadget Matrix J_{L_base} -/

/-- Exact row-entry value of Wee's binary matrix `J_{L_base}` at block `a = j * m + r`
    (with `r = i * k + t < n * k`), local row `rho = i' * k + t'`, and column `col = j' * k + tau`:
    nonzero ONLY when `j' = j` and `i' = i`, where it equals `bit_{t'}((2^(t + tau)) mod q)`. -/
def weeJEntry (q k L_base : Nat) (j : Fin L_base) (i t : Nat) (i' t' : Nat)
    (col : Fin (L_base * k)) : Nat :=
  if col.val / k = j.val ∧ i' = i ∧ t' < k then
    (((2 ^ (t + col.val % k)) % q) / 2 ^ t') % 2
  else 0

/-- Tight sparsity constant `kappa_q`: `1` for power-of-2 `q = 2^k`, and `k` otherwise. -/
def kappaQ (q k : Nat) : Nat :=
  if q = 2 ^ k then 1 else k

/-- Helper: sum over `col < L_base * k` of a function supported only in block `col / k = j`
    equals the sum over `tau < k` at `col = j * k + tau`. -/
theorem sumNat_block_collapse (L_base k : Nat) (hk : k ≥ 1) (j : Nat) (hj : j < L_base)
    (f : Nat → Nat) :
    sumNat (L_base * k) (fun col => if col.val / k = j then f (col.val % k) else 0) =
      sumNat k (fun tau => f tau.val) := by
  have hgen : ∀ (m : Nat),
      sumNat (m * k) (fun col => if col.val / k = j then f (col.val % k) else 0) =
        if j < m then sumNat k (fun tau => f tau.val) else 0 := by
    intro m
    induction m with
    | zero =>
      rw [sumNat_eq_cast (Nat.zero_mul k) (fun c => if c / k = j then f (c % k) else 0)]
      simp only [sumNat, Nat.not_lt_zero, ↓reduceIte]
    | succ m ih =>
      have hsplit : ∀ (r : Nat) (hr : r ≤ k),
          sumNat (m * k + r) (fun col => if col.val / k = j then f (col.val % k) else 0) =
          sumNat (m * k) (fun col => if col.val / k = j then f (col.val % k) else 0) +
          (if m = j then sumNat r (fun tau => f tau.val) else 0) := by
        intro r hr
        induction r with
        | zero => simp [sumNat]
        | succ r ihr =>
          change sumNat ((m * k + r) + 1) (fun col => if col.val / k = j then f (col.val % k) else 0) = _
          simp only [sumNat, Fin.val_castSucc, Fin.val_last]
          rw [ihr (by omega)]
          have hdiv : (m * k + r) / k = m := by
            rw [Nat.mul_comm m k, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : r < k), Nat.add_zero]
          have hmod : (m * k + r) % k = r := by
            rw [Nat.mul_comm m k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < k)]
          rw [hdiv, hmod]
          by_cases hmj : m = j
          · simp only [hmj, ↓reduceIte]; omega
          · simp only [hmj, ↓reduceIte, Nat.add_zero]
      have hcongr := sumNat_eq_cast (Nat.succ_mul m k) (fun c => if c / k = j then f (c % k) else 0)
      rw [hcongr, hsplit k (Nat.le_refl k), ih]
      by_cases hlt : j < m
      · have hne : m ≠ j := by omega
        have hlt2 : j < m + 1 := by omega
        simp [hlt, hne, hlt2]
      · by_cases heq : m = j
        · have hlt2 : j < m + 1 := by omega
          simp [heq]
        · have hlt2 : ¬(j < m + 1) := by omega
          simp [hlt, heq, hlt2]
  have hres := hgen L_base
  simp [hj] at hres
  exact hres

/-- Integer version of block collapse for `sumInt (n * k)`. -/
theorem sumInt_block_collapse (n k : Nat) (hk : k ≥ 1) (j : Nat) (hj : j < n)
    (f : Nat → Int) :
    sumInt (n * k) (fun col => if col.val / k = j then f col.val else 0) =
      sumInt k (fun tau => f (j * k + tau.val)) := by
  have hgen : ∀ (m : Nat),
      sumInt (m * k) (fun col => if col.val / k = j then f col.val else 0) =
        if j < m then sumInt k (fun tau => f (j * k + tau.val)) else 0 := by
    intro m
    induction m with
    | zero =>
      rw [sumInt_eq_cast (Nat.zero_mul k) (fun c => if c / k = j then f c else 0)]
      simp only [sumInt, Nat.not_lt_zero, ↓reduceIte]
    | succ m ih =>
      have hsplit : ∀ (r : Nat) (hr : r ≤ k),
          sumInt (m * k + r) (fun col => if col.val / k = j then f col.val else 0) =
          sumInt (m * k) (fun col => if col.val / k = j then f col.val else 0) +
          (if m = j then sumInt r (fun tau => f (j * k + tau.val)) else 0) := by
        intro r hr
        induction r with
        | zero => simp [sumInt]
        | succ r ihr =>
          change sumInt ((m * k + r) + 1) (fun col => if col.val / k = j then f col.val else 0) = _
          simp only [sumInt, Fin.val_castSucc, Fin.val_last]
          rw [ihr (by omega)]
          have hdiv : (m * k + r) / k = m := by
            rw [Nat.mul_comm m k, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : r < k), Nat.add_zero]
          rw [hdiv]
          by_cases hmj : m = j
          · subst hmj; simp only [↓reduceIte]; omega
          · simp only [hmj, ↓reduceIte, Int.add_zero]
      have hcongr := sumInt_eq_cast (Nat.succ_mul m k) (fun c => if c / k = j then f c else 0)
      rw [hcongr, hsplit k (Nat.le_refl k), ih]
      by_cases hlt : j < m
      · have hne : m ≠ j := by omega
        have hlt2 : j < m + 1 := by omega
        simp [hlt, hne, hlt2]
      · by_cases heq : m = j
        · simp [heq]
        · have hlt2 : ¬(j < m + 1) := by omega
          simp [hlt, heq, hlt2]
  have hres := hgen n
  simp [hj] at hres
  exact hres

/-- **Lemma 3.3 (Tight Row Sparsity of Wee's Matrix `J_{L_base}`):**
    For EVERY modulus `q >= 2` (`k >= 1`), EVERY `L_base >= 1`, and EVERY row of `J_{L_base}`,
    its row L1-norm is at most `kappaQ q k` (`1` when `q = 2^k`, and `k` otherwise)! -/
theorem weeJ_row_l1_le (q k L_base : Nat) (hk : k ≥ 1) (j : Fin L_base) (i t i' t' : Nat) :
    sumNat (L_base * k) (fun col => weeJEntry q k L_base j i t i' t' col) ≤ kappaQ q k := by
  by_cases hact : i' = i ∧ t' < k
  · rcases hact with ⟨hi, ht'⟩
    have hcongr : sumNat (L_base * k) (fun col => weeJEntry q k L_base j i t i' t' col) =
        sumNat (L_base * k) (fun col =>
          if col.val / k = j.val then (((2 ^ (t + col.val % k)) % q) / 2 ^ t') % 2 else 0) := by
      unfold weeJEntry
      have h1 : ∀ (n : Nat) (f g : Fin n → Nat), (∀ c, f c = g c) → sumNat n f = sumNat n g := by
        intro n f g hfg; induction n with
        | zero => rfl
        | succ n ih => simp [sumNat, hfg (Fin.last n), ih _ _ (fun c => hfg c.castSucc)]
      apply h1; intro col; simp [hi, ht']
    rw [hcongr, sumNat_block_collapse L_base k hk j.val j.isLt
      (fun rem => (((2 ^ (t + rem)) % q) / 2 ^ t') % 2)]
    unfold kappaQ
    by_cases hpow : q = 2 ^ k
    · -- Power-of-2 q = 2^k: bit t' of (2^(t + tau) mod 2^k) is 1 ONLY when t + tau = t'!
      simp only [hpow, ↓reduceIte]
      have hbit_ind : ∀ tau : Fin k,
          (((2 ^ (t + tau.val)) % 2 ^ k) / 2 ^ t') % 2 ≤ if t + tau.val = t' then 1 else 0 := by
        intro tau
        by_cases heq : t + tau.val = t'
        · simp only [heq, ↓reduceIte]
          have := Nat.mod_lt ((2 ^ t' % 2 ^ k) / 2 ^ t') (by decide : 0 < 2); omega
        · simp only [heq, ↓reduceIte]
          by_cases hge : t + tau.val ≥ k
          · have hdvd : 2 ^ k ∣ 2 ^ (t + tau.val) := Nat.pow_dvd_pow 2 hge
            rw [Nat.mod_eq_zero_of_dvd hdvd]; simp
          · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : t + tau.val < k))]
            by_cases hlt : t + tau.val < t'
            · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)]; simp
            · -- t' < t + tau.val => 2^(t + tau) / 2^t' = 2^(t + tau - t') is even!
              have hgt : t + tau.val > t' := by omega
              have hpow_eq : 2 ^ (t + tau.val) = 2 ^ t' * (2 * 2 ^ (t + tau.val - t' - 1)) := by
                have h1 : t + tau.val = t' + 1 + (t + tau.val - t' - 1) := by omega
                calc 2 ^ (t + tau.val) = 2 ^ (t' + 1 + (t + tau.val - t' - 1)) := congrArg (2 ^ ·) h1
                  _ = 2 ^ (t' + 1) * 2 ^ (t + tau.val - t' - 1) := Nat.pow_add 2 _ _
                  _ = (2 ^ t' * 2) * 2 ^ (t + tau.val - t' - 1) := by rw [Nat.pow_succ]
                  _ = 2 ^ t' * (2 * 2 ^ (t + tau.val - t' - 1)) := Nat.mul_assoc _ _ _
              rw [hpow_eq, Nat.mul_div_right _ (Nat.two_pow_pos t'), Nat.mul_mod_right]
              exact Nat.le_refl 0
      -- Sum of indicator (t + tau = t') over tau < k is <= 1!
      have hsum_ind : ∀ (m : Nat), sumNat m (fun tau => if t + tau.val = t' then 1 else 0) ≤ 1 := by
        intro m
        induction m with
        | zero => simp [sumNat]
        | succ m ih =>
          simp only [sumNat, Fin.val_castSucc, Fin.val_last]
          by_cases htm : t + m = t'
          · simp only [htm, ↓reduceIte]
            have hz : sumNat m (fun tau => if t + tau.val = t' then 1 else 0) = 0 := by
              have hzero : sumNat m (fun tau => if t + tau.val = t' then 1 else 0) ≤ sumNat m (fun _ => 0) := by
                apply sumNat_le_of_le; intro tau
                have hne : t + tau.val ≠ t' := by omega
                simp [hne]
              rw [sumNat_const, Nat.mul_zero] at hzero; omega
            omega
          · simp only [htm, ↓reduceIte, Nat.add_zero]; exact ih
      exact Nat.le_trans (sumNat_le_of_le k _ _ hbit_ind) (hsum_ind k)
    · -- General q != 2^k: sum of k bits is <= k!
      simp only [hpow, ↓reduceIte]
      calc sumNat k (fun tau => (((2 ^ (t + tau.val)) % q) / 2 ^ t') % 2)
          ≤ sumNat k (fun _ => 1) := by
            apply sumNat_le_of_le; intro tau
            have := Nat.mod_lt (((2 ^ (t + tau.val)) % q) / 2 ^ t') (by decide : 0 < 2); omega
        _ = k * 1 := sumNat_const k 1
        _ = k := Nat.mul_one k
  · -- Row outside active block is identically zero!
    have hz : sumNat (L_base * k) (fun col => weeJEntry q k L_base j i t i' t' col) ≤
        sumNat (L_base * k) (fun _ => 0) := by
      apply sumNat_le_of_le; intro col
      unfold weeJEntry
      have hnot : ¬(col.val / k = j.val ∧ i' = i ∧ t' < k) := fun ⟨_, h2, h3⟩ => hact ⟨h2, h3⟩
      simp [hnot]
    rw [sumNat_const, Nat.mul_zero] at hz
    omega

/-- Primitive tight gadget matrix `G_tight = I_n (x) g^T ∈ Z^{n × (n*k)}`. -/
def tightG (n k : Nat) : Mat n (n * k) :=
  fun i c => if c.val / k = i.val then gEntry (c.val % k) else 0

/-- **Lemma 3.3 / Theorem 3.4 (Exact Algebraic Gadget Identity for `J_{L_base}`):**
    Connects the exact `weeJEntry` formula bounded by `weeJ_row_l1_le` directly to its
    defining algebraic relation `(x^T (x) G_tight) * J_{L_base} ≡ M * G_{L_base} (mod q)`:
    for EVERY `q >= 2`, `k >= 1` (`q <= 2^k`), `n >= 1`, `L_base >= 1`, EVERY matrix
    `M : Mat n L_base` with entries in `[0, q)`, and EVERY `(i', col)`, setting
    `x(j, i, t) := bit_t(M i j)` satisfies
      `∑_{j, i, t} x(j, i, t) * (∑_{t'} 2^{t'} * weeJEntry(j, i, t, i', t', col)) ≡ (M * G_{L_base})_{i', col} (mod q)`! -/
theorem weeJ_gadget_identity
    {n L_base : Nat} (q k : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k)
    (M : Mat n L_base) (hM_lo : ∀ i j, 0 ≤ M i j) (hM_hi : ∀ i j, M i j < (q : Int))
    (i' : Fin n) (col : Fin (L_base * k)) :
    let xBit : Fin L_base → Fin n → Fin k → Int :=
      fun j i t => ((((M i j).toNat / 2 ^ t.val) % 2 : Nat) : Int)
    let lhs : Int :=
      sumInt L_base (fun j =>
        sumInt n (fun i =>
          sumInt k (fun t =>
            xBit j i t *
              sumInt k (fun t' =>
                gEntry t'.val * (weeJEntry q k L_base j i.val t.val i'.val t'.val col : Int)))))
    lhs % (q : Int) = matMul M (tightG L_base k) i' col % (q : Int) := by
  intro xBit lhs
  have hj0_lt : col.val / k < L_base := (Nat.div_lt_iff_lt_mul hk).mpr col.isLt
  let j0 : Fin L_base := ⟨col.val / k, hj0_lt⟩
  -- Helper: Kronecker-delta sum over Fin N
  have hdelta : ∀ (N : Nat) (idx : Fin N) (f : Fin N → Int),
      sumInt N (fun r => if r = idx then f r else 0) = f idx := by
    intro N idx f
    induction N with
    | zero => exact Fin.elim0 idx
    | succ N ih =>
      simp only [sumInt]
      by_cases hlast : idx = Fin.last N
      · subst hlast
        have hz : sumInt N (fun r => if r.castSucc = Fin.last N then f r.castSucc else 0) = 0 := by
          have h0 := sumInt_congr N (fun r => if r.castSucc = Fin.last N then f r.castSucc else 0)
            (fun _ => 0) (fun r => by have hne : r.castSucc ≠ Fin.last N := Fin.ne_of_lt (Fin.castSucc_lt_last r); simp [hne])
          rw [h0, sumInt_zero]
        rw [hz]; simp
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin N, idx = j'.castSucc :=
          ⟨⟨idx.val, by have := idx.isLt; have : idx.val ≠ N := fun h => hlast (Fin.ext h); omega⟩, rfl⟩
        have hne : Fin.last N ≠ j'.castSucc := fun h => hlast h.symm
        simp only [hne, ↓reduceIte, Int.add_zero]
        have hc : sumInt N (fun r => if r.castSucc = j'.castSucc then f r.castSucc else 0) =
            sumInt N (fun r => if r = j' then f r.castSucc else 0) := by
          apply sumInt_congr; intro r
          by_cases hr : r = j'
          · subst hr; simp
          · have hne2 : r.castSucc ≠ j'.castSucc := fun h => hr (Fin.castSucc_inj.mp h)
            simp [hr, hne2]
        rw [hc, ih j' (fun r => f r.castSucc)]
  -- Step 1: Evaluate the inner sum over t' for each (j, i, t) using binary_decomp_sum
  have hinner : ∀ (j : Fin L_base) (i : Fin n) (t : Fin k),
      sumInt k (fun t' => gEntry t'.val * (weeJEntry q k L_base j i.val t.val i'.val t'.val col : Int)) =
        if j = j0 ∧ i = i' then (((2 ^ (t.val + col.val % k)) % q : Nat) : Int) else 0 := by
    intro j i t
    by_cases hji : j = j0 ∧ i = i'
    · rcases hji with ⟨hj, hi⟩
      simp only [hj, hi, and_self, ↓reduceIte]
      have hcongr : sumInt k (fun t' => gEntry t'.val * (weeJEntry q k L_base j0 i'.val t.val i'.val t'.val col : Int)) =
          sumInt k (fun t' => ((((2 ^ (t.val + col.val % k) % q) / 2 ^ t'.val) % 2 : Nat) : Int) * (2 ^ t'.val : Nat)) := by
        apply sumInt_congr; intro t'
        unfold weeJEntry gEntry
        have hcond : col.val / k = j0.val ∧ i'.val = i'.val ∧ t'.val < k := ⟨rfl, rfl, t'.isLt⟩
        simp only [hcond, and_self, ↓reduceIte]
        exact Int.mul_comm _ _
      rw [hcongr, binary_decomp_sum]
      have hlt_2k : (2 ^ (t.val + col.val % k)) % q < 2 ^ k :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < q)) hq_le
      rw [Nat.mod_eq_of_lt hlt_2k]
    · simp only [hji, ↓reduceIte]
      have hz : sumInt k (fun t' => gEntry t'.val * (weeJEntry q k L_base j i.val t.val i'.val t'.val col : Int)) =
          sumInt k (fun _ => 0) := by
        apply sumInt_congr; intro t'
        unfold weeJEntry
        have hnot : ¬(col.val / k = j.val ∧ i'.val = i.val ∧ t'.val < k) := by
          intro ⟨h1, h2, _⟩
          exact hji ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
        simp only [hnot, ↓reduceIte]
        simp
      rw [hz, sumInt_zero]
  -- Step 2: Collapse the outer sums over j < L_base and i < n to (j0, i')
  have hlhs_collapse : lhs =
      sumInt k (fun t => xBit j0 i' t * (((2 ^ (t.val + col.val % k)) % q : Nat) : Int)) := by
    unfold lhs
    have h1 : sumInt L_base (fun j => sumInt n (fun i => sumInt k (fun t =>
        xBit j i t * sumInt k (fun t' => gEntry t'.val * (weeJEntry q k L_base j i.val t.val i'.val t'.val col : Int))))) =
        sumInt L_base (fun j => if j = j0 then
          sumInt n (fun i => if i = i' then
            sumInt k (fun t => xBit j i t * (((2 ^ (t.val + col.val % k)) % q : Nat) : Int))
          else 0)
        else 0) := by
      apply sumInt_congr; intro j
      by_cases hj : j = j0
      · simp only [hj, ↓reduceIte]
        apply sumInt_congr; intro i
        by_cases hi : i = i'
        · simp only [hi, ↓reduceIte]
          apply sumInt_congr; intro t
          rw [hinner j0 i' t]; simp
        · simp only [hi, ↓reduceIte]
          have hz : sumInt k (fun t => xBit j0 i t *
              sumInt k (fun t' => gEntry t'.val * (weeJEntry q k L_base j0 i.val t.val i'.val t'.val col : Int))) =
              sumInt k (fun _ => 0) := by
            apply sumInt_congr; intro t
            rw [hinner j0 i t]; simp [hi]
          rw [hz, sumInt_zero]
      · simp only [hj, ↓reduceIte]
        have hz_n : sumInt n (fun i => sumInt k (fun t => xBit j i t *
            sumInt k (fun t' => gEntry t'.val * (weeJEntry q k L_base j i.val t.val i'.val t'.val col : Int)))) =
            sumInt n (fun _ => 0) := by
          apply sumInt_congr; intro i
          have hz_k : sumInt k (fun t => xBit j i t *
              sumInt k (fun t' => gEntry t'.val * (weeJEntry q k L_base j i.val t.val i'.val t'.val col : Int))) =
              sumInt k (fun _ => 0) := by
            apply sumInt_congr; intro t
            rw [hinner j i t]; simp [hj]
          rw [hz_k, sumInt_zero]
        rw [hz_n, sumInt_zero]
    rw [h1, hdelta L_base j0 _, hdelta n i' _]
  -- Step 3: Reduce LHS mod q and reconstruct M i' j0 * 2^(col % k) via binary_decomp_sum
  have hlhs_mod : lhs % (q : Int) = (M i' j0 * gEntry (col.val % k)) % (q : Int) := by
    rw [hlhs_collapse]
    have hmod_step : sumInt k (fun t => xBit j0 i' t * (((2 ^ (t.val + col.val % k)) % q : Nat) : Int)) % (q : Int) =
        sumInt k (fun t => xBit j0 i' t * ((2 ^ t.val : Nat) * gEntry (col.val % k))) % (q : Int) := by
      apply sumInt_mod_congr; intro t
      have hpow : (((2 ^ (t.val + col.val % k)) % q : Nat) : Int) % (q : Int) =
          (((2 ^ t.val : Nat) : Int) * gEntry (col.val % k)) % (q : Int) := by
        unfold gEntry
        rw [← Int.natCast_mul, ← Nat.pow_add, Int.natCast_emod, Int.emod_emod]
      rw [Int.mul_emod, hpow, ← Int.mul_emod]
    rw [hmod_step]
    have hpull : sumInt k (fun t => xBit j0 i' t * ((2 ^ t.val : Nat) * gEntry (col.val % k))) =
        gEntry (col.val % k) * sumInt k (fun t => xBit j0 i' t * (2 ^ t.val : Nat)) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro t
      rw [Int.mul_comm (gEntry (col.val % k)), Int.mul_assoc]
    rw [hpull]
    have hbin : sumInt k (fun t => xBit j0 i' t * (2 ^ t.val : Nat)) = M i' j0 := by
      change sumInt k (fun t => ((((M i' j0).toNat / 2 ^ t.val) % 2 : Nat) : Int) * (2 ^ t.val : Nat)) = M i' j0
      rw [binary_decomp_sum]
      have hlo := hM_lo i' j0
      have hhi := hM_hi i' j0
      have htoNat_lt : (M i' j0).toNat < 2 ^ k := by omega
      rw [Nat.mod_eq_of_lt htoNat_lt]
      omega
    rw [hbin, Int.mul_comm]
  -- Step 4: Evaluate RHS (M * tightG L_base k) i' col = M i' j0 * gEntry (col % k)
  have hrhs_eq : matMul M (tightG L_base k) i' col = M i' j0 * gEntry (col.val % k) := by
    unfold matMul tightG
    have hcongr : sumInt L_base (fun j => M i' j * (if col.val / k = j.val then gEntry (col.val % k) else 0)) =
        sumInt L_base (fun j => if j = j0 then M i' j * gEntry (col.val % k) else 0) := by
      apply sumInt_congr; intro j
      by_cases hj : j = j0
      · subst hj; simp [j0]
      · have hne : col.val / k ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hj, hne]
    rw [hcongr, hdelta L_base j0 _]
  rw [hlhs_mod, hrhs_eq]

/-! ### 2. Theorem 3.4 Part 1 & Theorem 4.1: Unconditional R/sigma-Independence -/

/-- **Wee's Fundamental Linear Base Identity (Eq. (6)) for Arbitrary `(W, R)`:**
    Given `B_{i,j} ≡ W_i * R_j + delta_{i,j} * G (mod q)` for arbitrary `W_i ∈ Z^{n × m}`,
    arbitrary `R_j ∈ Z^{m × m}` (even uniformly random mod q!), and ANY integer vector
    `x : Fin L0 → Int`, let `C := ∑_i x_i * W_i`. Then for every column block `j < L0`:
      `C * (-R_j) ≡ x_j * G - ∑_i x_i * B_{i,j} (mod q)`! -/
theorem wee_base_identity_mod_q
    {n m L0 : Nat} (q : Nat)
    (W : Fin L0 → Mat n m) (R : Fin L0 → Mat m m) (G : Mat n m)
    (B : Fin L0 → Fin L0 → Mat n m)
    (hB : ∀ i j, matModEq q (B i j) (matAdd (matMul (W i) (R j)) (if i = j then G else fun _ _ => 0)))
    (x : Fin L0 → Int) (j : Fin L0) :
    let C : Mat n m := fun r c => sumInt L0 (fun i => x i * W i r c)
    let rhs : Mat n m := fun r c => x j * G r c - sumInt L0 (fun i => x i * B i j r c)
    matModEq q (matMul C (matNeg (R j))) rhs := by
  intro C rhs r c
  -- Compute ∑_i x_i * B_{i,j} ≡ ∑_i x_i * (W_i * R_j) + x_j * G (mod q)
  have hBsum : sumInt L0 (fun i => x i * B i j r c) % (q : Int) =
      (sumInt L0 (fun i => x i * matMul (W i) (R j) r c) + x j * G r c) % (q : Int) := by
    have h1 : sumInt L0 (fun i => x i * B i j r c) % (q : Int) =
        sumInt L0 (fun i => x i * (matMul (W i) (R j) r c + (if i = j then G r c else 0))) % (q : Int) := by
      apply sumInt_mod_congr; intro i
      rw [Int.mul_emod, hB i j r c, ← Int.mul_emod]
      unfold matAdd
      by_cases hij : i = j <;> simp [hij]
    have h2 : sumInt L0 (fun i => x i * (matMul (W i) (R j) r c + (if i = j then G r c else 0))) =
        sumInt L0 (fun i => x i * matMul (W i) (R j) r c) +
        sumInt L0 (fun i => if i = j then x i * G r c else 0) := by
      rw [← sumInt_add]
      apply sumInt_congr; intro i
      by_cases hij : i = j <;> simp [hij, Int.mul_add]
    have hdelta : ∀ (N : Nat) (j0 : Fin N) (f : Fin N → Int),
        sumInt N (fun i => if i = j0 then f i else 0) = f j0 := by
      intro N j0 f
      induction N with
      | zero => exact Fin.elim0 j0
      | succ N ih =>
        simp only [sumInt]
        by_cases hlast : j0 = Fin.last N
        · subst hlast
          have hz : sumInt N (fun i => if i.castSucc = Fin.last N then f i.castSucc else 0) = 0 := by
            have h0 : sumInt N (fun i => if i.castSucc = Fin.last N then f i.castSucc else 0) = sumInt N (fun _ => 0) := by
              apply sumInt_congr; intro i
              have hne : i.castSucc ≠ Fin.last N := Fin.ne_of_lt (Fin.castSucc_lt_last i)
              simp [hne]
            rw [h0, sumInt_zero]
          rw [hz]; simp
        · obtain ⟨j', rfl⟩ : ∃ j' : Fin N, j0 = j'.castSucc :=
            ⟨⟨j0.val, by have := j0.isLt; have : j0.val ≠ N := fun h => hlast (Fin.ext h); omega⟩, rfl⟩
          have hne : Fin.last N ≠ j'.castSucc := fun h => hlast h.symm
          simp only [hne, ↓reduceIte, Int.add_zero]
          have hcongr : sumInt N (fun i => if i.castSucc = j'.castSucc then f i.castSucc else 0) =
              sumInt N (fun i => if i = j' then f i.castSucc else 0) := by
            apply sumInt_congr; intro i
            by_cases hij : i = j'
            · subst hij; simp
            · have hne2 : i.castSucc ≠ j'.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
              simp [hij, hne2]
          rw [hcongr, ih j' (fun i => f i.castSucc)]
    rw [h1, h2, hdelta L0 j (fun i => x i * G r c)]
  -- Show (C * (-R_j))_{r,c} = -(∑_i x_i * (W_i * R_j)_{r,c}) over Z!
  have hlhs : matMul C (matNeg (R j)) r c = -(sumInt L0 (fun i => x i * matMul (W i) (R j) r c)) := by
    unfold matMul matNeg C
    have h1 : sumInt m (fun u => sumInt L0 (fun i => x i * W i r u) * -(R j u c)) =
        sumInt m (fun u => sumInt L0 (fun i => -(x i * (W i r u * R j u c)))) := by
      apply sumInt_congr; intro u
      rw [Int.mul_comm, ← sumInt_mul_left]
      apply sumInt_congr; intro i
      have : -(R j u c) * (x i * W i r u) = -(x i * (W i r u * R j u c)) := by
        rw [Int.neg_mul, Int.mul_comm (R j u c), Int.mul_assoc]
      exact this
    rw [h1, sumInt_swap]
    have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun i => -(f i)) = -(sumInt N f) := by
      intro N f; induction N with
      | zero => simp [sumInt]
      | succ N ih => simp [sumInt, ih]; omega
    have h2 : sumInt L0 (fun i => sumInt m (fun u => -(x i * (W i r u * R j u c)))) =
        sumInt L0 (fun i => -(x i * sumInt m (fun u => W i r u * R j u c))) := by
      apply sumInt_congr; intro i
      rw [hneg, ← sumInt_mul_left]
    rw [h2, hneg]
  -- Combine hlhs and hBsum mod q!
  change matMul C (matNeg (R j)) r c % (q : Int) = (x j * G r c - sumInt L0 (fun i => x i * B i j r c)) % (q : Int)
  rw [hlhs, Int.sub_emod, hBsum, ← Int.sub_emod]
  have hcancel : x j * G r c - (sumInt L0 (fun i => x i * matMul (W i) (R j) r c) + x j * G r c) =
      -(sumInt L0 (fun i => x i * matMul (W i) (R j) r c)) := by omega
  rw [hcancel]

/-- **Theorem 3.4 Part 1 & Theorem 4.1 (Single Recursive Doubling Step, R-Independent):**
    Given two child commitments `C_b * V_half ≡ M_b - B * Z_b (mod q)` with `||Z_b||_inf <= B_prev`,
    a top base commitment `C' * V_base ≡ (C0 * G_base0 + C1 * G_base1) - B * Z' (mod q)` whose
    base opening `Z'` has row L1-norm `<= kappa_q` (independent of `R`!), and binary gadget
    decompositions `X0, X1` satisfying `G_base0 * X0 ≡ V_half`, `G_base1 * X0 ≡ 0`,
    `G_base0 * X1 ≡ 0`, `G_base1 * X1 ≡ V_half (mod q)`, derives the merged doubling relation
    for `Z_next_b = Z' * X_b + Z_b`:
      1. `C' * (V_base * X_b) ≡ M_b - B * Z_next_b (mod q)` (exact congruence), and
      2. `||Z_next_b||_inf <= B_prev + kappa_q` strictly over `Z` (**zero dependence on R!**). -/
theorem wee_doubling_step_R_independent
    {n m K N_half N_base : Nat} (q kappa B_prev : Nat)
    (B : Mat n K) (C' : Mat n m) (V_base : Mat m N_base)
    (Z' : Mat K N_base) (X0 X1 : Mat N_base N_half)
    (M0 M1 : Mat n N_half) (Z0 Z1 : Mat K N_half)
    (C0 C1 : Mat n m) (V_half : Mat m N_half) (G_base0 G_base1 : Mat m N_base)
    -- Child commitment equations:
    (hC0 : matModEq q (matMul C0 V_half) (matSub M0 (matMul B Z0)))
    (hC1 : matModEq q (matMul C1 V_half) (matSub M1 (matMul B Z1)))
    -- Top base commitment equation: C' * V_base ≡ C0 * G_base0 + C1 * G_base1 - B * Z' (mod q)
    (hTopBase : matModEq q (matMul C' V_base)
      (matSub (matAdd (matMul C0 G_base0) (matMul C1 G_base1)) (matMul B Z')))
    -- Gadget decomposition identities for X0, X1:
    (hGX00 : matModEq q (matMul G_base0 X0) V_half)
    (hGX10 : matModEq q (matMul G_base1 X0) (fun _ _ => 0))
    (hGX01 : matModEq q (matMul G_base0 X1) (fun _ _ => 0))
    (hGX11 : matModEq q (matMul G_base1 X1) V_half)
    -- Pure R-independent norm hypotheses:
    (hZ'_l1 : matRowL1Le Z' kappa)
    (hX0_bin : matBinary X0) (hX1_bin : matBinary X1)
    (hZ0_inf : matInfNormLe Z0 B_prev) (hZ1_inf : matInfNormLe Z1 B_prev) :
    let Z_next0 := matAdd (matMul Z' X0) Z0
    let Z_next1 := matAdd (matMul Z' X1) Z1
    matModEq q (matMul C' (matMul V_base X0)) (matSub M0 (matMul B Z_next0)) ∧
    matModEq q (matMul C' (matMul V_base X1)) (matSub M1 (matMul B Z_next1)) ∧
    matInfNormLe Z_next0 (B_prev + kappa) ∧
    matInfNormLe Z_next1 (B_prev + kappa) := by
  -- Helper: multiplying a matrix by the zero matrix mod q yields zero mod q
  have hMulZero : ∀ (A : Mat n m) (U : Mat m N_half),
      matModEq q U (fun _ _ => 0) → matModEq q (matMul A U) (fun _ _ => 0) := by
    intro A U hU i j
    have h1 := matMul_mod_right q A U (fun _ _ => 0) hU i j
    have hz : sumInt m (fun r => A i r * (0 : Int)) = 0 :=
      (sumInt_congr m (fun r => A i r * (0 : Int)) (fun _ => 0) (fun r => Int.mul_zero _)).trans (sumInt_zero m)
    change matMul A U i j % (q : Int) = 0 % (q : Int)
    rw [h1]
    unfold matMul
    rw [hz]
  -- Derive C' * (V_base * X0) ≡ C0 * V_half - B * (Z' * X0) (mod q) from hTopBase + hGX00 + hGX10
  have hTop0 : matModEq q (matMul C' (matMul V_base X0))
      (matSub (matMul C0 V_half) (matMul B (matMul Z' X0))) := by
    intro i j
    rw [← matMul_assoc, matMul_mod_left q _ _ X0 hTopBase i j]
    have hdist : matMul (matSub (matAdd (matMul C0 G_base0) (matMul C1 G_base1)) (matMul B Z')) X0 =
        matSub (matAdd (matMul C0 (matMul G_base0 X0)) (matMul C1 (matMul G_base1 X0)))
          (matMul B (matMul Z' X0)) := by
      funext r c
      change sumInt N_base (fun u => ((matMul C0 G_base0 r u + matMul C1 G_base1 r u) - matMul B Z' r u) * X0 u c) =
        (matMul C0 (matMul G_base0 X0) r c + matMul C1 (matMul G_base1 X0) r c) - matMul B (matMul Z' X0) r c
      rw [← matMul_assoc C0 G_base0 X0, ← matMul_assoc C1 G_base1 X0, ← matMul_assoc B Z' X0]
      unfold matMul
      have hsub : ∀ (a b c : Int), (a - b) * c = a * c + -(b * c) := fun a b c => by rw [Int.sub_mul]; omega
      have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun u => -(f u)) = -(sumInt N f) := by
        intro N f; induction N with
        | zero => simp [sumInt]
        | succ N ih => simp [sumInt, ih]; omega
      have h1 : sumInt N_base (fun u => ((sumInt m (fun s => C0 r s * G_base0 s u) +
          sumInt m (fun s => C1 r s * G_base1 s u)) - sumInt K (fun s => B r s * Z' s u)) * X0 u c) =
          sumInt N_base (fun u => (sumInt m (fun s => C0 r s * G_base0 s u) * X0 u c +
            sumInt m (fun s => C1 r s * G_base1 s u) * X0 u c) +
            -(sumInt K (fun s => B r s * Z' s u) * X0 u c)) := by
        apply sumInt_congr; intro u; rw [hsub, Int.add_mul]
      rw [h1, sumInt_add, sumInt_add, hneg]; omega
    rw [hdist]
    unfold matSub matAdd
    rw [Int.sub_emod, Int.add_emod,
      matMul_mod_right q C0 (matMul G_base0 X0) V_half hGX00 i j,
      hMulZero C1 (matMul G_base1 X0) hGX10 i j,
      Int.zero_emod, Int.add_zero, Int.emod_emod, ← Int.sub_emod]
  -- Derive C' * (V_base * X1) ≡ C1 * V_half - B * (Z' * X1) (mod q) from hTopBase + hGX01 + hGX11
  have hTop1 : matModEq q (matMul C' (matMul V_base X1))
      (matSub (matMul C1 V_half) (matMul B (matMul Z' X1))) := by
    intro i j
    rw [← matMul_assoc, matMul_mod_left q _ _ X1 hTopBase i j]
    have hdist : matMul (matSub (matAdd (matMul C0 G_base0) (matMul C1 G_base1)) (matMul B Z')) X1 =
        matSub (matAdd (matMul C0 (matMul G_base0 X1)) (matMul C1 (matMul G_base1 X1)))
          (matMul B (matMul Z' X1)) := by
      funext r c
      change sumInt N_base (fun u => ((matMul C0 G_base0 r u + matMul C1 G_base1 r u) - matMul B Z' r u) * X1 u c) =
        (matMul C0 (matMul G_base0 X1) r c + matMul C1 (matMul G_base1 X1) r c) - matMul B (matMul Z' X1) r c
      rw [← matMul_assoc C0 G_base0 X1, ← matMul_assoc C1 G_base1 X1, ← matMul_assoc B Z' X1]
      unfold matMul
      have hsub : ∀ (a b c : Int), (a - b) * c = a * c + -(b * c) := fun a b c => by rw [Int.sub_mul]; omega
      have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun u => -(f u)) = -(sumInt N f) := by
        intro N f; induction N with
        | zero => simp [sumInt]
        | succ N ih => simp [sumInt, ih]; omega
      have h1 : sumInt N_base (fun u => ((sumInt m (fun s => C0 r s * G_base0 s u) +
          sumInt m (fun s => C1 r s * G_base1 s u)) - sumInt K (fun s => B r s * Z' s u)) * X1 u c) =
          sumInt N_base (fun u => (sumInt m (fun s => C0 r s * G_base0 s u) * X1 u c +
            sumInt m (fun s => C1 r s * G_base1 s u) * X1 u c) +
            -(sumInt K (fun s => B r s * Z' s u) * X1 u c)) := by
        apply sumInt_congr; intro u; rw [hsub, Int.add_mul]
      rw [h1, sumInt_add, sumInt_add, hneg]; omega
    rw [hdist]
    unfold matSub matAdd
    rw [Int.sub_emod, Int.add_emod,
      hMulZero C0 (matMul G_base0 X1) hGX01 i j,
      matMul_mod_right q C1 (matMul G_base1 X1) V_half hGX11 i j,
      Int.zero_emod, Int.zero_add, Int.emod_emod, ← Int.sub_emod]
  -- Combine with child commitments hC0, hC1:
  have hCong : ∀ (C_b : Mat n m) (X_b : Mat N_base N_half) (M_b : Mat n N_half) (Z_b : Mat K N_half),
      matModEq q (matMul C_b V_half) (matSub M_b (matMul B Z_b)) →
      matModEq q (matMul C' (matMul V_base X_b)) (matSub (matMul C_b V_half) (matMul B (matMul Z' X_b))) →
      matModEq q (matMul C' (matMul V_base X_b)) (matSub M_b (matMul B (matAdd (matMul Z' X_b) Z_b))) := by
    intro C_b X_b M_b Z_b hCb hTb i j
    rw [hTb i j]
    unfold matSub
    rw [Int.sub_emod, hCb i j, ← Int.sub_emod, matMul_add_left]
    unfold matAdd matSub
    have harith : M_b i j - matMul B Z_b i j - matMul B (matMul Z' X_b) i j =
        M_b i j - (matMul B (matMul Z' X_b) i j + matMul B Z_b i j) := by omega
    rw [harith]
  -- Norm bound for half b = 0, 1:
  have hNorm : ∀ (X_b : Mat N_base N_half) (Z_b : Mat K N_half),
      matBinary X_b → matInfNormLe Z_b B_prev →
      matInfNormLe (matAdd (matMul Z' X_b) Z_b) (B_prev + kappa) := by
    intro X_b Z_b hXb hZb i j
    unfold matAdd
    have h1 := Int.natAbs_add_le (matMul Z' X_b i j) (Z_b i j)
    have h2 := matMul_rowL1_binary_bound Z' X_b kappa hZ'_l1 hXb i j
    have h3 := hZb i j
    omega
  exact ⟨hCong C0 X0 M0 Z0 hC0 hTop0, hCong C1 X1 M1 Z1 hC1 hTop1,
    hNorm X0 Z0 hX0_bin hZ0_inf, hNorm X1 Z1 hX1_bin hZ1_inf⟩

/-- **Theorem 3.4 Part 1 & Theorem 4.1 (`d`-Level Inductive Doubling Bound `1 + d * kappaQ q k`):**
    Wires `weeJ_row_l1_le` (through `kappaQ q k`) and `wee_doubling_step_R_independent` across
    `d` recursive doubling levels: starting from binary base openings `||Z_base||_inf <= 1`
    and merging at each level via a top base commitment whose opening `Z'_lvl` is formed by
    scaling rows of `J_{L_base}` by binary bits (hence `matRowL1Le Z'_lvl (kappaQ q k)` by
    `weeJ_row_l1_le`), every level `d` satisfies both the congruence `C_d * V_d ≡ M_d - B * Z_d (mod q)`
    and the strictly `R`-independent bound `||Z_d||_inf <= 1 + d * kappaQ q k` over `Z`! -/
theorem wee_recursive_doubling_R_independent
    {n m K L_base : Nat} (q k : Nat) (hk : k ≥ 1)
    (B : Mat n K) (V_base : Mat m (L_base * k))
    (G_base0 G_base1 : Mat m (L_base * k))
    (N_of : Nat → Nat)
    (C_lvl : Nat → Mat n m)
    (V_lvl : ∀ lvl, Mat m (N_of lvl))
    (M_lvl : ∀ lvl, Mat n (N_of lvl))
    (Z_lvl : ∀ lvl, Mat K (N_of lvl))
    -- Base level 0 (binary opening ||Z_0||_inf <= 1):
    (hBase_eq : matModEq q (matMul (C_lvl 0) (V_lvl 0)) (matSub (M_lvl 0) (matMul B (Z_lvl 0))))
    (hBase_norm : matInfNormLe (Z_lvl 0) 1)
    -- At each level `lvl -> lvl + 1`, we merge two children (here modeled along any branch
    -- via a binary gadget decomposition `X_lvl` and a top base opening `Z'_lvl` whose rows are
    -- binary-bit-scaled rows of `J_{L_base}`):
    (Z'_lvl : Nat → Mat K (L_base * k))
    (X_lvl : ∀ lvl, Mat (L_base * k) (N_of (lvl + 1)))
    (C_sib : Nat → Mat n m)
    (V_in : ∀ lvl, Mat m (N_of (lvl + 1)))
    (Z_in : ∀ lvl, Mat K (N_of (lvl + 1)))
    (hChild_eq : ∀ lvl,
      matModEq q (matMul (C_lvl lvl) (V_in lvl)) (matSub (M_lvl (lvl + 1)) (matMul B (Z_in lvl))))
    (hChild_norm : ∀ lvl B_prev, matInfNormLe (Z_lvl lvl) B_prev → matInfNormLe (Z_in lvl) B_prev)
    (hTopBase : ∀ lvl, matModEq q (matMul (C_lvl (lvl + 1)) V_base)
      (matSub (matAdd (matMul (C_lvl lvl) G_base0) (matMul (C_sib lvl) G_base1)) (matMul B (Z'_lvl lvl))))
    (hV_step : ∀ lvl, V_lvl (lvl + 1) = matMul V_base (X_lvl lvl))
    (hZ_step : ∀ lvl, Z_lvl (lvl + 1) = matAdd (matMul (Z'_lvl lvl) (X_lvl lvl)) (Z_in lvl))
    (hGX0 : ∀ lvl, matModEq q (matMul G_base0 (X_lvl lvl)) (V_in lvl))
    (hGX1 : ∀ lvl, matModEq q (matMul G_base1 (X_lvl lvl)) (fun _ _ => 0))
    (hX_bin : ∀ lvl, matBinary (X_lvl lvl))
    -- Each row of `Z'_lvl` is a binary bit times a row of `weeJEntry q k L_base` (discharged via `weeJ_row_l1_le`!):
    (hZ'_from_J : ∀ lvl (row : Fin K),
      ∃ (bit : Nat) (j : Fin L_base) (i t i' t' : Nat),
        (bit = 0 ∨ bit = 1) ∧
        ∀ col : Fin (L_base * k), (Z'_lvl lvl row col).natAbs ≤ bit * weeJEntry q k L_base j i t i' t' col) :
    ∀ d : Nat,
      matModEq q (matMul (C_lvl d) (V_lvl d)) (matSub (M_lvl d) (matMul B (Z_lvl d))) ∧
      matInfNormLe (Z_lvl d) (1 + d * kappaQ q k) := by
  have hZ'_l1 : ∀ lvl, matRowL1Le (Z'_lvl lvl) (kappaQ q k) := by
    intro lvl row
    rcases hZ'_from_J lvl row with ⟨bit, j, i, t, i', t', hbit, hle⟩
    calc sumNat (L_base * k) (fun col => (Z'_lvl lvl row col).natAbs)
        ≤ sumNat (L_base * k) (fun col => weeJEntry q k L_base j i t i' t' col) := by
          apply sumNat_le_of_le; intro col
          have h1 := hle col
          rcases hbit with hb0 | hb1
          · rw [hb0, Nat.zero_mul] at h1; omega
          · rw [hb1, Nat.one_mul] at h1; exact h1
      _ ≤ kappaQ q k := weeJ_row_l1_le q k L_base hk j i t i' t'
  intro d
  induction d with
  | zero =>
    simpa using And.intro hBase_eq hBase_norm
  | succ d ih =>
    rcases ih with ⟨_, ihNorm⟩
    have hZin_norm := hChild_norm d (1 + d * kappaQ q k) ihNorm
    -- Derive C_{d+1} * (V_base * X_d) ≡ C_d * V_in_d - B * (Z'_d * X_d) (mod q)
    have hMulZero : ∀ (A : Mat n m) (U : Mat m (N_of (d + 1))),
        matModEq q U (fun _ _ => 0) → matModEq q (matMul A U) (fun _ _ => 0) := by
      intro A U hU i j
      have h1 := matMul_mod_right q A U (fun _ _ => 0) hU i j
      have hz : sumInt m (fun r => A i r * (0 : Int)) = 0 :=
        (sumInt_congr m (fun r => A i r * (0 : Int)) (fun _ => 0) (fun r => Int.mul_zero _)).trans (sumInt_zero m)
      change matMul A U i j % (q : Int) = 0 % (q : Int)
      rw [h1]; unfold matMul; rw [hz]
    have hTop : matModEq q (matMul (C_lvl (d + 1)) (matMul V_base (X_lvl d)))
        (matSub (matMul (C_lvl d) (V_in d)) (matMul B (matMul (Z'_lvl d) (X_lvl d)))) := by
      intro i j
      rw [← matMul_assoc, matMul_mod_left q _ _ (X_lvl d) (hTopBase d) i j]
      have hdist : matMul (matSub (matAdd (matMul (C_lvl d) G_base0) (matMul (C_sib d) G_base1)) (matMul B (Z'_lvl d))) (X_lvl d) =
          matSub (matAdd (matMul (C_lvl d) (matMul G_base0 (X_lvl d))) (matMul (C_sib d) (matMul G_base1 (X_lvl d))))
            (matMul B (matMul (Z'_lvl d) (X_lvl d))) := by
        funext r c
        change sumInt (L_base * k) (fun u => ((matMul (C_lvl d) G_base0 r u + matMul (C_sib d) G_base1 r u) - matMul B (Z'_lvl d) r u) * X_lvl d u c) = _
        have h1 : sumInt (L_base * k) (fun u => ((matMul (C_lvl d) G_base0 r u + matMul (C_sib d) G_base1 r u) - matMul B (Z'_lvl d) r u) * X_lvl d u c) =
            sumInt (L_base * k) (fun u => (matMul (C_lvl d) G_base0 r u * X_lvl d u c + matMul (C_sib d) G_base1 r u * X_lvl d u c) + -(matMul B (Z'_lvl d) r u * X_lvl d u c)) := by
          apply sumInt_congr; intro u; rw [Int.sub_mul, Int.add_mul]; omega
        have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun u => -(f u)) = -(sumInt N f) := by
          intro N f; induction N with
          | zero => simp [sumInt]
          | succ N ihn => simp [sumInt, ihn]; omega
        rw [h1, sumInt_add, sumInt_add, hneg]
        change (matMul (matMul (C_lvl d) G_base0) (X_lvl d) r c + matMul (matMul (C_sib d) G_base1) (X_lvl d) r c) +
            -(matMul (matMul B (Z'_lvl d)) (X_lvl d) r c) = _
        rw [matMul_assoc, matMul_assoc, matMul_assoc]
        unfold matSub matAdd; omega
      rw [hdist]
      unfold matSub matAdd
      have hm0 := matMul_mod_right q (C_lvl d) (matMul G_base0 (X_lvl d)) (V_in d) (hGX0 d) i j
      have hm1 := hMulZero (C_sib d) (matMul G_base1 (X_lvl d)) (hGX1 d) i j
      rw [Int.sub_emod, Int.add_emod, hm0, hm1]
      simp [Int.sub_emod]
    have heq : matModEq q (matMul (C_lvl (d + 1)) (V_lvl (d + 1))) (matSub (M_lvl (d + 1)) (matMul B (Z_lvl (d + 1)))) := by
      rw [hV_step d, hZ_step d]
      intro i j
      rw [hTop i j]
      unfold matSub
      rw [Int.sub_emod, hChild_eq d i j, ← Int.sub_emod, matMul_add_left]
      unfold matAdd matSub
      have hsimp : (M_lvl (d + 1) i j - matMul B (Z_in d) i j) - matMul B (matMul (Z'_lvl d) (X_lvl d)) i j =
          M_lvl (d + 1) i j - (matMul B (matMul (Z'_lvl d) (X_lvl d)) i j + matMul B (Z_in d) i j) := by omega
      rw [hsimp]
    have hnorm : matInfNormLe (Z_lvl (d + 1)) (1 + (d + 1) * kappaQ q k) := by
      rw [hZ_step d]
      intro i j
      change (matMul (Z'_lvl d) (X_lvl d) i j + Z_in d i j).natAbs ≤ _
      have h1 := Int.natAbs_add_le (matMul (Z'_lvl d) (X_lvl d) i j) (Z_in d i j)
      have h2 := matMul_rowL1_binary_bound (Z'_lvl d) (X_lvl d) (kappaQ q k) (hZ'_l1 d) (hX_bin d) i j
      have h3 := hZin_norm i j
      have hadd : (1 + d * kappaQ q k) + kappaQ q k = 1 + (d + 1) * kappaQ q k := by
        rw [Nat.succ_mul]; omega
      omega
    exact ⟨heq, hnorm⟩

/-! ### 3. Theorem 3.6: Direct Column-Wise Bilinear Diagonalization & Rank-K Kernel K -/

/-- **Theorem 3.6 (Self-Referential Cancellation -> Tight Gadget Trapdoor):**
    If `C_F * V_tilde ≡ G_tight * e_{s0} + G_tight * C * V_tilde + B * z_{s0} (mod q)`
    and `G_tight * C ≡ C_F (mod q)`, then `C_F * V_tilde` cancels identically modulo `q`,
    yielding `B * z_{s0} ≡ -G_tight * e_{s0} (mod q)`! -/
theorem diagonalization_cancellation
    {n K m_g w : Nat} (q : Nat)
    (B : Mat n K) (G_tight : Mat n m_g)
    (C_F : Mat n w) (C_dec : Mat m_g w) (V_tilde : Mat w 1)
    (e_s0 : Mat m_g 1) (z_s0 : Mat K 1)
    (hKey : matModEq q (matMul C_F V_tilde)
      (matAdd (matAdd (matMul G_tight e_s0) (matMul (matMul G_tight C_dec) V_tilde)) (matMul B z_s0)))
    (hDec : matModEq q (matMul G_tight C_dec) C_F) :
    matModEq q (matMul B z_s0) (matNeg (matMul G_tight e_s0)) := by
  intro i j
  have h1 := hKey i j
  have h2 : matMul (matMul G_tight C_dec) V_tilde i j % (q : Int) = matMul C_F V_tilde i j % (q : Int) :=
    matMul_mod_left q (matMul G_tight C_dec) C_F V_tilde hDec i j
  unfold matAdd at h1
  have hsub : (matMul C_F V_tilde i j -
      ((matMul G_tight e_s0 i j + matMul (matMul G_tight C_dec) V_tilde i j) + matMul B z_s0 i j)) % (q : Int) = 0 := by
    rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod]
  have hcancel : (matMul C_F V_tilde i j -
      ((matMul G_tight e_s0 i j + matMul (matMul G_tight C_dec) V_tilde i j) + matMul B z_s0 i j)) % (q : Int) =
      (-(matMul G_tight e_s0 i j) - matMul B z_s0 i j) % (q : Int) := by
    have hrearr1 : matMul C_F V_tilde i j -
        ((matMul G_tight e_s0 i j + matMul (matMul G_tight C_dec) V_tilde i j) + matMul B z_s0 i j) =
        (matMul C_F V_tilde i j - matMul (matMul G_tight C_dec) V_tilde i j) +
        (-(matMul G_tight e_s0 i j) - matMul B z_s0 i j) := by omega
    rw [hrearr1, Int.add_emod, Int.sub_emod (matMul C_F V_tilde i j), h2, Int.sub_self,
      Int.zero_emod, Int.zero_add, Int.emod_emod]
  rw [hcancel] at hsub
  unfold matNeg
  -- From (-G*e - B*z) % q = 0, deduce (B*z) % q = (-G*e) % q!
  have hfinal : (matMul B z_s0 i j) % (q : Int) =
      (matMul B z_s0 i j + (-(matMul G_tight e_s0 i j) - matMul B z_s0 i j)) % (q : Int) := by
    rw [Int.add_emod, hsub, Int.add_zero, Int.emod_emod]
  have hsimp : matMul B z_s0 i j + (-(matMul G_tight e_s0 i j) - matMul B z_s0 i j) =
      -(matMul G_tight e_s0 i j) := by omega
  rw [hfinal, hsimp]

/-- Block-diagonal gadget kernel matrix `S_tight = I_n (x) S_1 ∈ Z^{(n*k) × (n*k)}`. -/
def blockS (q n k : Nat) (hk : k ≥ 1) : Mat (n * k) (n * k) :=
  fun r c =>
    if r.val / k = c.val / k then
      S1Entry q k ⟨r.val % k, Nat.mod_lt r.val hk⟩ ⟨c.val % k, Nat.mod_lt c.val hk⟩
    else 0

/-- `G_tight * S_tight ≡ 0 (mod q)` for every `n >= 1`, `q >= 2`, `k >= 1` (`q <= 2^k`). -/
theorem tightG_mul_blockS_mod_q (q n k : Nat) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k) :
    matModEq q (matMul (tightG n k) (blockS q n k hk)) (fun _ _ => 0) := by
  intro i j
  unfold matMul tightG blockS
  by_cases hij : i.val = j.val / k
  · have hcongr : sumInt (n * k) (fun r =>
        (if r.val / k = i.val then gEntry (r.val % k) else 0) *
        (if r.val / k = j.val / k then S1Entry q k ⟨r.val % k, Nat.mod_lt r.val hk⟩ ⟨j.val % k, Nat.mod_lt j.val hk⟩ else 0)) =
        sumInt (n * k) (fun r =>
          if r.val / k = i.val then
            gEntry (r.val % k) * S1Entry q k ⟨r.val % k, Nat.mod_lt r.val hk⟩ ⟨j.val % k, Nat.mod_lt j.val hk⟩
          else 0) := by
      apply sumInt_congr; intro r
      by_cases hr : r.val / k = i.val
      · simp [hr, ← hij]
      · simp [hr]
    rw [hcongr, sumInt_block_collapse n k hk i.val i.isLt
      (fun r => gEntry (r % k) * S1Entry q k ⟨r % k, Nat.mod_lt r hk⟩ ⟨j.val % k, Nat.mod_lt j.val hk⟩)]
    have hmod_tau : sumInt k (fun tau =>
        gEntry ((i.val * k + tau.val) % k) *
        S1Entry q k ⟨(i.val * k + tau.val) % k, Nat.mod_lt _ hk⟩ ⟨j.val % k, Nat.mod_lt j.val hk⟩) =
        mulS1 q k (fun t => gEntry t.val) ⟨j.val % k, Nat.mod_lt j.val hk⟩ := by
      unfold mulS1
      apply sumInt_congr; intro tau
      have hm : (i.val * k + tau.val) % k = tau.val := by
        rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt tau.isLt]
      have hfin : (⟨(i.val * k + tau.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = tau := Fin.ext hm
      rw [hfin, hm]
    rw [hmod_tau, gadget_kernel_mod_q q k hk hq_le]
    simp
  · have hz : sumInt (n * k) (fun r =>
        (if r.val / k = i.val then gEntry (r.val % k) else 0) *
        (if r.val / k = j.val / k then S1Entry q k ⟨r.val % k, Nat.mod_lt r.val hk⟩ ⟨j.val % k, Nat.mod_lt j.val hk⟩ else 0)) =
        sumInt (n * k) (fun _ => 0) := by
      apply sumInt_congr; intro r
      by_cases h1 : r.val / k = i.val
      · simp [h1, hij]
      · simp [h1]
    rw [hz, sumInt_zero]

/-- Every column of `blockS q n k` has L1-norm at most `k + 1`. -/
theorem blockS_col_l1_le (q n k : Nat) (hk : k ≥ 1) :
    matColL1Le (blockS q n k hk) (k + 1) := by
  intro j
  unfold blockS
  have hj_div : j.val / k < n := (Nat.div_lt_iff_lt_mul hk).mpr j.isLt
  let f : Nat → Nat := fun rem =>
    if h : rem < k then (S1Entry q k ⟨rem, h⟩ ⟨j.val % k, Nat.mod_lt j.val hk⟩).natAbs else 0
  have hcongr : sumNat (n * k) (fun r =>
      (if r.val / k = j.val / k then
        S1Entry q k ⟨r.val % k, Nat.mod_lt r.val hk⟩ ⟨j.val % k, Nat.mod_lt j.val hk⟩
      else 0).natAbs) =
      sumNat (n * k) (fun r => if r.val / k = j.val / k then f (r.val % k) else 0) := by
    have h1 : ∀ (m : Nat) (a b : Fin m → Nat), (∀ c, a c = b c) → sumNat m a = sumNat m b := by
      intro m a b hfg; induction m with
      | zero => rfl
      | succ m ih => simp [sumNat, hfg (Fin.last m), ih _ _ (fun c => hfg c.castSucc)]
    apply h1; intro r
    by_cases h : r.val / k = j.val / k
    · simp [h, f, Nat.mod_lt r.val hk]
    · simp [h]
  rw [hcongr, sumNat_block_collapse n k hk (j.val / k) hj_div f]
  have hcongr2 : sumNat k (fun tau => f tau.val) =
      sumNat k (fun tau => (S1Entry q k tau ⟨j.val % k, Nat.mod_lt j.val hk⟩).natAbs) := by
    have h1 : ∀ (m : Nat) (a b : Fin m → Nat), (∀ c, a c = b c) → sumNat m a = sumNat m b := by
      intro m a b hfg; induction m with
      | zero => rfl
      | succ m ih => simp [sumNat, hfg (Fin.last m), ih _ _ (fun c => hfg c.castSucc)]
    apply h1; intro tau; simp [f, tau.isLt]
  rw [hcongr2]
  exact S1_col_l1_le q k hk ⟨j.val % k, Nat.mod_lt j.val hk⟩

/-- Row-injectivity of `blockS q n k` over `Z` (and hence `Q`):
    if `v^T * blockS = 0`, then `v = 0` identically! -/
theorem blockS_row_injective (q n k : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k)
    (v : Fin (n * k) → Int)
    (hzero : ∀ j : Fin (n * k), sumInt (n * k) (fun r => v r * blockS q n k hk r j) = 0) :
    ∀ r : Fin (n * k), v r = 0 := by
  intro r
  have hi : r.val / k < n := (Nat.div_lt_iff_lt_mul hk).mpr r.isLt
  have hblk_lt : ∀ (t : Nat), t < k → (r.val / k) * k + t < n * k := by
    intro t ht
    have h1 : (r.val / k + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.succ_mul] at h1; omega
  let vi : Fin k → Int := fun t => v ⟨(r.val / k) * k + t.val, hblk_lt t.val t.isLt⟩
  have hvi_zero : ∀ j_loc : Fin k, mulS1 q k vi j_loc = 0 := by
    intro j_loc
    let j_glob : Fin (n * k) := ⟨(r.val / k) * k + j_loc.val, hblk_lt j_loc.val j_loc.isLt⟩
    have hdiv_j : j_glob.val / k = r.val / k := by
      change ((r.val / k) * k + j_loc.val) / k = r.val / k
      rw [Nat.mul_comm (r.val / k) k, Nat.mul_add_div hk, Nat.div_eq_of_lt j_loc.isLt, Nat.add_zero]
    have hmod_j : j_glob.val % k = j_loc.val := by
      change ((r.val / k) * k + j_loc.val) % k = j_loc.val
      rw [Nat.mul_comm (r.val / k) k, Nat.mul_add_mod, Nat.mod_eq_of_lt j_loc.isLt]
    have hglob := hzero j_glob
    let gfun : Nat → Int := fun idx =>
      if h : idx < n * k then v ⟨idx, h⟩ * S1Entry q k ⟨idx % k, Nat.mod_lt idx hk⟩ j_loc else 0
    have hcongr : sumInt (n * k) (fun idx => v idx * blockS q n k hk idx j_glob) =
        sumInt (n * k) (fun idx => if idx.val / k = r.val / k then gfun idx.val else 0) := by
      apply sumInt_congr; intro idx
      unfold blockS
      have hjeq : (⟨j_glob.val % k, Nat.mod_lt j_glob.val hk⟩ : Fin k) = j_loc := Fin.ext hmod_j
      rw [hdiv_j, hjeq]
      by_cases h1 : idx.val / k = r.val / k
      · simp [h1, gfun, idx.isLt]
      · simp [h1]
    rw [hcongr, sumInt_block_collapse n k hk (r.val / k) hi gfun] at hglob
    have heq_mul : sumInt k (fun tau => gfun ((r.val / k) * k + tau.val)) = mulS1 q k vi j_loc := by
      unfold mulS1
      apply sumInt_congr; intro tau
      have hlt := hblk_lt tau.val tau.isLt
      have hm : ((r.val / k) * k + tau.val) % k = tau.val := by
        rw [Nat.mul_comm (r.val / k) k, Nat.mul_add_mod, Nat.mod_eq_of_lt tau.isLt]
      have hfin : (⟨((r.val / k) * k + tau.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = tau := Fin.ext hm
      simp only [gfun, hlt, ↓reduceDIte, hfin, vi]
    rw [← heq_mul, hglob]
  have hall := mulS1_injective q k hq hk hq_le vi hvi_zero ⟨r.val % k, Nat.mod_lt r.val hk⟩
  have hreq : (⟨(r.val / k) * k + r.val % k, hblk_lt (r.val % k) (Nat.mod_lt r.val hk)⟩ : Fin (n * k)) = r := by
    apply Fin.ext
    have hdiv := Nat.div_add_mod r.val k
    rw [Nat.mul_comm] at hdiv; exact hdiv
  change v _ = 0 at hall
  rw [hreq] at hall
  exact hall

/-- **Theorem 3.6 (Kernel Matrix `K = [I_K + Z_{F,C} * G_tight^{-1}(B) | -Z_{F,C} * S]`):**
    Given any gadget trapdoor `Z_FC ∈ Z^{K × (n*k)}` with `B * Z_FC ≡ -G_tight (mod q)` and
    `||Z_FC||_inf <= B_Z`, and binary decomposition `GinvB` with `G_tight * GinvB ≡ B (mod q)`:
      1. `B * K_left ≡ 0 (mod q)` and `B * K_right ≡ 0 (mod q)`;
      2. Full row rank over `Z` (and `Q`): if `y^T * K_left = 0` and `y^T * K_right = 0`,
         then `y = 0` identically;
      3. `||K_left||_inf <= 1 + (n * k) * B_Z` and `||K_right||_inf <= (k + 1) * B_Z`! -/
theorem kernel_K_valid_full_rank_norm
    {n k K : Nat} (q B_Z : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k)
    (B : Mat n K) (Z_FC : Mat K (n * k)) (GinvB : Mat (n * k) K)
    (hTrap : matModEq q (matMul B Z_FC) (matNeg (tightG n k)))
    (hGinvB : matModEq q (matMul (tightG n k) GinvB) B)
    (hGinvB_bin : matBinary GinvB)
    (hZ_norm : matInfNormLe Z_FC B_Z) :
    let S := blockS q n k hk
    let K_left : Mat K K := matAdd (matId K) (matMul Z_FC GinvB)
    let K_right : Mat K (n * k) := matNeg (matMul Z_FC S)
    matModEq q (matMul B K_left) (fun _ _ => 0) ∧
    matModEq q (matMul B K_right) (fun _ _ => 0) ∧
    (∀ y : Fin K → Int,
      (∀ j, sumInt K (fun i => y i * K_left i j) = 0) →
      (∀ j, sumInt K (fun i => y i * K_right i j) = 0) →
      ∀ i, y i = 0) ∧
    matInfNormLe K_left (1 + (n * k) * B_Z) ∧
    matInfNormLe K_right ((k + 1) * B_Z) := by
  intro S K_left K_right
  -- (1a) B * K_left ≡ B + (-G_tight) * GinvB ≡ B - B ≡ 0 (mod q)
  have hBK_left : matModEq q (matMul B K_left) (fun _ _ => 0) := by
    intro i j
    have hmul_id : matMul B (matId K) i j = B i j := by
      unfold matMul matId
      have hdelta : ∀ (N : Nat) (j0 : Fin N) (f : Fin N → Int),
          sumInt N (fun r => f r * (if r = j0 then 1 else 0)) = f j0 := by
        intro N j0 f; induction N with
        | zero => exact Fin.elim0 j0
        | succ N ih =>
          simp only [sumInt]
          by_cases hlast : j0 = Fin.last N
          · subst hlast
            have hz : sumInt N (fun r => f r.castSucc * (if r.castSucc = Fin.last N then 1 else 0)) = 0 := by
              have h0 : sumInt N (fun r => f r.castSucc * (if r.castSucc = Fin.last N then 1 else 0)) = sumInt N (fun _ => 0) := by
                apply sumInt_congr; intro r
                have hne : r.castSucc ≠ Fin.last N := Fin.ne_of_lt (Fin.castSucc_lt_last r)
                simp [hne]
              rw [h0, sumInt_zero]
            rw [hz]; simp
          · obtain ⟨j', rfl⟩ : ∃ j' : Fin N, j0 = j'.castSucc :=
              ⟨⟨j0.val, by have := j0.isLt; have : j0.val ≠ N := fun h => hlast (Fin.ext h); omega⟩, rfl⟩
            have hne : Fin.last N ≠ j'.castSucc := fun h => hlast h.symm
            simp only [hne, ↓reduceIte, Int.mul_zero, Int.add_zero]
            have hc : sumInt N (fun r => f r.castSucc * (if r.castSucc = j'.castSucc then 1 else 0)) =
                sumInt N (fun r => f r.castSucc * (if r = j' then 1 else 0)) := by
              apply sumInt_congr; intro r
              by_cases hr : r = j'
              · subst hr; simp
              · have hne2 : r.castSucc ≠ j'.castSucc := fun h => hr (Fin.castSucc_inj.mp h)
                simp [hr, hne2]
            rw [hc, ih j' (fun r => f r.castSucc)]
      exact hdelta K j (fun r => B i r)
    have h1 : matMul B K_left = matAdd (matMul B (matId K)) (matMul (matMul B Z_FC) GinvB) := by
      change matMul B (matAdd (matId K) (matMul Z_FC GinvB)) = _
      rw [matMul_add_left, matMul_assoc]
    rw [h1]
    unfold matAdd
    rw [hmul_id, Int.add_emod]
    have h2 : matMul (matMul B Z_FC) GinvB i j % (q : Int) =
        matMul (matNeg (tightG n k)) GinvB i j % (q : Int) :=
      matMul_mod_left q (matMul B Z_FC) (matNeg (tightG n k)) GinvB hTrap i j
    have h3 : matMul (matNeg (tightG n k)) GinvB i j = -(matMul (tightG n k) GinvB i j) := by
      unfold matMul matNeg
      have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun r => -(f r)) = -(sumInt N f) := by
        intro N f; induction N with
        | zero => simp [sumInt]
        | succ N ih => simp [sumInt, ih]; omega
      rw [← hneg]
      apply sumInt_congr; intro r; exact Int.neg_mul _ _
    rw [h2, h3, ← Int.add_emod]
    have h4 : (B i j + -(matMul (tightG n k) GinvB i j)) % (q : Int) =
        (B i j - matMul (tightG n k) GinvB i j) % (q : Int) := by
      have : B i j + -(matMul (tightG n k) GinvB i j) = B i j - matMul (tightG n k) GinvB i j := by omega
      rw [this]
    rw [h4, Int.sub_emod, hGinvB i j, Int.sub_self, Int.zero_emod]
  -- (1b) B * K_right ≡ -((-G_tight) * S) = G_tight * S ≡ 0 (mod q)
  have hBK_right : matModEq q (matMul B K_right) (fun _ _ => 0) := by
    intro i j
    have hneg_mul : ∀ {a b c : Nat} (A : Mat a b) (X : Mat b c),
        matMul A (matNeg X) = matNeg (matMul A X) := by
      intro a b c A X; funext r s; unfold matMul matNeg
      have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun t => -(f t)) = -(sumInt N f) := by
        intro N f; induction N with
        | zero => simp [sumInt]
        | succ N ih => simp [sumInt, ih]; omega
      rw [← hneg]; apply sumInt_congr; intro t; exact Int.mul_neg _ _
    have h1 : matMul B K_right = matNeg (matMul (matMul B Z_FC) S) := by
      change matMul B (matNeg (matMul Z_FC S)) = _
      rw [hneg_mul, matMul_assoc]
    rw [h1]
    unfold matNeg
    have h2 : matMul (matMul B Z_FC) S i j % (q : Int) =
        matMul (matNeg (tightG n k)) S i j % (q : Int) :=
      matMul_mod_left q (matMul B Z_FC) (matNeg (tightG n k)) S hTrap i j
    have h3 : matMul (matNeg (tightG n k)) S i j = -(matMul (tightG n k) S i j) := by
      unfold matMul matNeg
      have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun t => -(f t)) = -(sumInt N f) := by
        intro N f; induction N with
        | zero => simp [sumInt]
        | succ N ih => simp [sumInt, ih]; omega
      rw [← hneg]; apply sumInt_congr; intro t; exact Int.neg_mul _ _
    have hneg_mod : ∀ x : Int, (-x) % (q : Int) = (0 - x % (q : Int)) % (q : Int) := by
      intro x
      calc (-x) % (q : Int) = (0 - x) % (q : Int) := by simp
        _ = (0 % (q : Int) - x % (q : Int)) % (q : Int) := Int.sub_emod 0 x (q : Int)
        _ = (0 - x % (q : Int)) % (q : Int) := by rw [Int.zero_emod]
    rw [hneg_mod, h2, h3, hneg_mod, tightG_mul_blockS_mod_q q n k hk hq_le i j]
    simp
  -- (2) Full row rank over Z/Q: y^T * K_right = 0 => (y^T * Z_FC) * S = 0 => y^T * Z_FC = 0 => y = 0!
  have hRank : ∀ y : Fin K → Int,
      (∀ j, sumInt K (fun i => y i * K_left i j) = 0) →
      (∀ j, sumInt K (fun i => y i * K_right i j) = 0) →
      ∀ i, y i = 0 := by
    intro y hKL hKR
    let v : Fin (n * k) → Int := fun r => sumInt K (fun i => y i * Z_FC i r)
    have hvS : ∀ j : Fin (n * k), sumInt (n * k) (fun r => v r * S r j) = 0 := by
      intro j
      have hswap : sumInt (n * k) (fun r => v r * S r j) =
          -(sumInt K (fun i => y i * K_right i j)) := by
        change sumInt (n * k) (fun r => sumInt K (fun i => y i * Z_FC i r) * S r j) =
          -(sumInt K (fun i => y i * -(matMul Z_FC S i j)))
        have h1 : sumInt (n * k) (fun r => sumInt K (fun i => y i * Z_FC i r) * S r j) =
            sumInt (n * k) (fun r => sumInt K (fun i => (y i * Z_FC i r) * S r j)) := by
          apply sumInt_congr; intro r
          rw [Int.mul_comm, ← sumInt_mul_left]
          apply sumInt_congr; intro i; exact Int.mul_comm _ _
        rw [h1, sumInt_swap]
        have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun t => -(f t)) = -(sumInt N f) := by
          intro N f; induction N with
          | zero => simp [sumInt]
          | succ N ih => simp [sumInt, ih]; omega
        rw [← hneg]
        apply sumInt_congr; intro i
        unfold matMul
        rw [Int.mul_neg, Int.neg_neg, ← sumInt_mul_left]
        apply sumInt_congr; intro r; exact Int.mul_assoc _ _ _
      rw [hswap, hKR j]; simp
    have hv0 : ∀ r, v r = 0 := blockS_row_injective q n k hq hk hq_le v hvS
    -- Now y^T * K_left = y^T * I_K + (y^T * Z_FC) * GinvB = y^T + 0 = y^T = 0!
    intro j
    have hL := hKL j
    have hsplit : sumInt K (fun i => y i * K_left i j) =
        y j + sumInt (n * k) (fun r => v r * GinvB r j) := by
      change sumInt K (fun i => y i * (matId K i j + matMul Z_FC GinvB i j)) = _
      have h1 : sumInt K (fun i => y i * (matId K i j + matMul Z_FC GinvB i j)) =
          sumInt K (fun i => y i * matId K i j) + sumInt K (fun i => y i * matMul Z_FC GinvB i j) := by
        rw [← sumInt_add]; apply sumInt_congr; intro i; exact Int.mul_add _ _ _
      have hdelta : sumInt K (fun i => y i * matId K i j) = y j := by
        unfold matId
        have hd : ∀ (N : Nat) (j0 : Fin N) (f : Fin N → Int),
            sumInt N (fun i => f i * (if i = j0 then 1 else 0)) = f j0 := by
          intro N j0 f; induction N with
          | zero => exact Fin.elim0 j0
          | succ N ih =>
            simp only [sumInt]
            by_cases hlast : j0 = Fin.last N
            · subst hlast
              have hz : sumInt N (fun r => f r.castSucc * (if r.castSucc = Fin.last N then 1 else 0)) = 0 := by
                have h0 : sumInt N (fun r => f r.castSucc * (if r.castSucc = Fin.last N then 1 else 0)) = sumInt N (fun _ => 0) := by
                  apply sumInt_congr; intro r
                  have hne : r.castSucc ≠ Fin.last N := Fin.ne_of_lt (Fin.castSucc_lt_last r)
                  simp [hne]
                rw [h0, sumInt_zero]
              rw [hz]; simp
            · obtain ⟨j', rfl⟩ : ∃ j' : Fin N, j0 = j'.castSucc :=
                ⟨⟨j0.val, by have := j0.isLt; have : j0.val ≠ N := fun h => hlast (Fin.ext h); omega⟩, rfl⟩
              have hne : Fin.last N ≠ j'.castSucc := fun h => hlast h.symm
              simp only [hne, ↓reduceIte, Int.mul_zero, Int.add_zero]
              have hc : sumInt N (fun r => f r.castSucc * (if r.castSucc = j'.castSucc then 1 else 0)) =
                  sumInt N (fun r => f r.castSucc * (if r = j' then 1 else 0)) := by
                apply sumInt_congr; intro r
                by_cases hr : r = j'
                · subst hr; simp
                · have hne2 : r.castSucc ≠ j'.castSucc := fun h => hr (Fin.castSucc_inj.mp h)
                  simp [hr, hne2]
              rw [hc, ih j' (fun r => f r.castSucc)]
        exact hd K j y
      have h2 : sumInt K (fun i => y i * matMul Z_FC GinvB i j) =
          sumInt (n * k) (fun r => v r * GinvB r j) := by
        unfold matMul v
        have hA : sumInt K (fun i => y i * sumInt (n * k) (fun r => Z_FC i r * GinvB r j)) =
            sumInt K (fun i => sumInt (n * k) (fun r => (y i * Z_FC i r) * GinvB r j)) := by
          apply sumInt_congr; intro i; rw [← sumInt_mul_left]
          apply sumInt_congr; intro r; exact (Int.mul_assoc _ _ _).symm
        have hB : sumInt (n * k) (fun r => sumInt K (fun i => y i * Z_FC i r) * GinvB r j) =
            sumInt (n * k) (fun r => sumInt K (fun i => (y i * Z_FC i r) * GinvB r j)) := by
          apply sumInt_congr; intro r; rw [Int.mul_comm, ← sumInt_mul_left]
          apply sumInt_congr; intro i; exact Int.mul_comm _ _
        rw [hA, hB, sumInt_swap]
      rw [h1, hdelta, h2]
    have hvG0 : sumInt (n * k) (fun r => v r * GinvB r j) = 0 := by
      have h0 : sumInt (n * k) (fun r => v r * GinvB r j) = sumInt (n * k) (fun _ => 0) := by
        apply sumInt_congr; intro r; rw [hv0 r, Int.zero_mul]
      rw [h0, sumInt_zero]
    rw [hsplit, hvG0, Int.add_zero] at hL
    exact hL
  -- (3) Norm bounds: ||K_left||_inf <= 1 + (n*k)*B_Z and ||K_right||_inf <= (k+1)*B_Z
  have hGinvB_col : matColL1Le GinvB (n * k) := by
    intro j
    calc sumNat (n * k) (fun r => (GinvB r j).natAbs)
        ≤ sumNat (n * k) (fun _ => 1) := by
          apply sumNat_le_of_le; intro r
          rcases hGinvB_bin r j with h0 | h1
          · rw [h0]; simp
          · rw [h1]; simp
      _ = (n * k) * 1 := sumNat_const _ 1
      _ = n * k := Nat.mul_one _
  have hNorm_left : matInfNormLe K_left (1 + (n * k) * B_Z) := by
    intro i j
    change (matId K i j + matMul Z_FC GinvB i j).natAbs ≤ _
    have h1 := Int.natAbs_add_le (matId K i j) (matMul Z_FC GinvB i j)
    have h2 : (matId K i j).natAbs ≤ 1 := by
      unfold matId; split <;> decide
    have h3 := matMul_inf_colL1_bound Z_FC GinvB B_Z (n * k) hZ_norm hGinvB_col i j
    have hcomm : B_Z * (n * k) = (n * k) * B_Z := Nat.mul_comm _ _
    omega
  have hNorm_right : matInfNormLe K_right ((k + 1) * B_Z) := by
    intro i j
    change (-(matMul Z_FC S i j)).natAbs ≤ _
    rw [Int.natAbs_neg]
    have h1 := matMul_inf_colL1_bound Z_FC S B_Z (k + 1) hZ_norm (blockS_col_l1_le q n k hk) i j
    have hcomm : B_Z * (k + 1) = (k + 1) * B_Z := Nat.mul_comm _ _
    omega
  exact ⟨hBK_left, hBK_right, hRank, hNorm_left, hNorm_right⟩

/-! ### 4. Theorem 4.4 Part 1: Full Pre-Projection Multi-Block LWE Secret Recovery -/

/-- **Theorem 4.4 (Part 1, Full Pre-Projection Multi-Block Exact LWE Secret Recovery for All `q >= 2`):**
    Given ANY public matrix `B ∈ Z^{n × K}`, gadget trapdoor `Z_FC ∈ Z^{K × (n*k)}` satisfying
    `B * Z_FC ≡ -G_tight (mod q)` with `||Z_FC||_inf <= B_Z`, and LWE sample
    `v^T ≡ s^T * B + e^T (mod q)` with `||e||_inf <= B_e` and `2 * (k + 1) * K * B_e * B_Z < q`:
    computing Eqs. (15)--(18) directly from `(v, Z_FC, blockS)`:
      1. `y^T := -(v^T * Z_FC)`,
      2. `w^T := center_q(y^T * blockS)`,
      3. `N_i := recoverE0Num(w_{i*k .. i*k + k - 1})`,
      4. `e_hat_{ik} := N_i / q`, `s_hat_i := (y_{ik} - e_hat_{ik}) mod q`,
    recovers `q | N_i`, `e_hat_{ik} = (-e^T * Z_FC)_{ik}`, and `s_hat_i = s_i mod q`
    **identically for EVERY secret coordinate `i ∈ [n]`** and **EVERY prime or composite `q >= 2`**! -/
theorem direct_lwe_multi_block_recovery
    {n k K : Nat} (q B_e B_Z : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hq_le : q ≤ 2 ^ k)
    (B : Mat n K) (Z_FC : Mat K (n * k))
    (s : Mat 1 n) (e : Mat 1 K) (v : Mat 1 K)
    (hTrap : matModEq q (matMul B Z_FC) (matNeg (tightG n k)))
    (hLWE : matModEq q v (matAdd (matMul s B) e))
    (hZ_norm : matInfNormLe Z_FC B_Z)
    (he_norm : matInfNormLe e B_e)
    (hnoise : 2 * (k + 1) * (K * B_e * B_Z) < q) :
    let y : Mat 1 (n * k) := matNeg (matMul v Z_FC)
    let e_tilde : Mat 1 (n * k) := matNeg (matMul e Z_FC)
    let S : Mat (n * k) (n * k) := blockS q n k hk
    let yS : Mat 1 (n * k) := matMul y S
    ∀ (i : Fin n),
      have hi0 : i.val * k < n * k := by
        have h1 : (i.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.succ_mul] at h1; omega
      have hblk : ∀ t : Fin k, i.val * k + t.val < n * k := by
        intro t
        have h1 : (i.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.succ_mul] at h1; omega
      let w_i : Fin k → Int := fun j => centerQ q (yS ⟨0, by omega⟩ ⟨i.val * k + j.val, hblk j⟩)
      recoverE0Num q k hk w_i % (q : Int) = 0 ∧
      recoverE0Num q k hk w_i / (q : Int) = e_tilde ⟨0, by omega⟩ ⟨i.val * k, hi0⟩ ∧
      (y ⟨0, by omega⟩ ⟨i.val * k, hi0⟩ - recoverE0Num q k hk w_i / (q : Int)) % (q : Int) =
        s ⟨0, by omega⟩ i % (q : Int) := by
  intro y e_tilde S yS i hi0 hblk w_i
  -- Step 1: Projected equation y ≡ s * G_tight + e_tilde (mod q)
  have hy_eq : matModEq q y (matAdd (matMul s (tightG n k)) e_tilde) := by
    intro r c
    have h1 := matMul_mod_left q v (matAdd (matMul s B) e) Z_FC hLWE r c
    have hdist : matMul (matAdd (matMul s B) e) Z_FC r c =
        matMul s (matMul B Z_FC) r c + matMul e Z_FC r c := by
      rw [matMul_add_right, matMul_assoc]; rfl
    have h2 := matMul_mod_right q s (matMul B Z_FC) (matNeg (tightG n k)) hTrap r c
    have hneg_mul : matMul s (matNeg (tightG n k)) r c = -(matMul s (tightG n k) r c) := by
      unfold matMul matNeg
      have hneg : ∀ (N : Nat) (f : Fin N → Int), sumInt N (fun u => -(f u)) = -(sumInt N f) := by
        intro N f; induction N with
        | zero => simp [sumInt]
        | succ N ih => simp [sumInt, ih]; omega
      have hA : sumInt n (fun u => s r u * -(tightG n k u c)) =
          sumInt n (fun u => -(s r u * tightG n k u c)) := by
        apply sumInt_congr; intro u; exact Int.mul_neg _ _
      rw [hA, hneg]
    change (-(matMul v Z_FC r c)) % (q : Int) = (matMul s (tightG n k) r c + -(matMul e Z_FC r c)) % (q : Int)
    have hsub : (-(matMul v Z_FC r c)) % (q : Int) = (0 - matMul v Z_FC r c) % (q : Int) := by simp
    rw [hsub, Int.sub_emod, h1, hdist, Int.add_emod, h2, hneg_mul, ← Int.add_emod, ← Int.sub_emod]
    have hsimp : 0 - (-(matMul s (tightG n k) r c) + matMul e Z_FC r c) =
        matMul s (tightG n k) r c + -(matMul e Z_FC r c) := by omega
    rw [hsimp]
  -- Step 2: (s * G_tight)_{0, i*k + t} = s_{0, i} * gEntry t
  have hsG : ∀ t : Fin k,
      matMul s (tightG n k) ⟨0, by omega⟩ ⟨i.val * k + t.val, hblk t⟩ =
        s ⟨0, by omega⟩ i * gEntry t.val := by
    intro t
    unfold matMul tightG
    have hdiv : (i.val * k + t.val) / k = i.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
    have hmod : (i.val * k + t.val) % k = t.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    have hdelta : ∀ (N : Nat) (i0 : Fin N) (f : Fin N → Int),
        sumInt N (fun u => if u = i0 then f u else 0) = f i0 := by
      intro N i0 f; induction N with
      | zero => exact Fin.elim0 i0
      | succ N ih =>
        simp only [sumInt]
        by_cases hlast : i0 = Fin.last N
        · subst hlast
          have hz : sumInt N (fun u => if u.castSucc = Fin.last N then f u.castSucc else 0) = 0 := by
            have h0 : sumInt N (fun u => if u.castSucc = Fin.last N then f u.castSucc else 0) =
                sumInt N (fun _ => 0) := by
              apply sumInt_congr; intro u
              have hne : u.castSucc ≠ Fin.last N := Fin.ne_of_lt (Fin.castSucc_lt_last u)
              simp [hne]
            rw [h0, sumInt_zero]
          rw [hz]; simp
        · obtain ⟨i', rfl⟩ : ∃ i' : Fin N, i0 = i'.castSucc :=
            ⟨⟨i0.val, by have := i0.isLt; have : i0.val ≠ N := fun h => hlast (Fin.ext h); omega⟩, rfl⟩
          have hne : Fin.last N ≠ i'.castSucc := fun h => hlast h.symm
          simp only [hne, ↓reduceIte, Int.add_zero]
          have hc : sumInt N (fun u => if u.castSucc = i'.castSucc then f u.castSucc else 0) =
              sumInt N (fun u => if u = i' then f u.castSucc else 0) := by
            apply sumInt_congr; intro u
            by_cases hu : u = i'
            · subst hu; simp
            · have hne2 : u.castSucc ≠ i'.castSucc := fun h => hu (Fin.castSucc_inj.mp h)
              simp [hu, hne2]
          rw [hc, ih i' (fun u => f u.castSucc)]
    have hcongr : sumInt n (fun r => s ⟨0, by omega⟩ r * (if (i.val * k + t.val) / k = r.val then gEntry ((i.val * k + t.val) % k) else 0)) =
        sumInt n (fun u => if u = i then s ⟨0, by omega⟩ u * gEntry t.val else 0) := by
      apply sumInt_congr; intro u
      rw [hdiv, hmod]
      by_cases hu : u = i
      · subst hu; simp
      · have huv : i.val ≠ u.val := fun h => hu (Fin.ext h.symm)
        simp [hu, huv]
    change sumInt n (fun r => s ⟨0, by omega⟩ r * (if (i.val * k + t.val) / k = r.val then gEntry ((i.val * k + t.val) % k) else 0)) = _
    rw [hcongr, hdelta n i (fun u => s ⟨0, by omega⟩ u * gEntry t.val)]
  -- Step 3: Projected error norm ||e_tilde||_inf <= K * B_e * B_Z
  have he_tilde_bound : ∀ idx : Fin (n * k), (e_tilde ⟨0, by omega⟩ idx).natAbs ≤ K * B_e * B_Z := by
    intro idx
    change (-(matMul e Z_FC ⟨0, by omega⟩ idx)).natAbs ≤ _
    rw [Int.natAbs_neg]
    have hZ_col : matColL1Le Z_FC (K * B_Z) := by
      intro c
      calc sumNat K (fun r => (Z_FC r c).natAbs)
          ≤ sumNat K (fun _ => B_Z) := sumNat_le_of_le K _ _ (fun r => hZ_norm r c)
        _ = K * B_Z := sumNat_const K B_Z
    have hmul := matMul_inf_colL1_bound e Z_FC B_e (K * B_Z) he_norm hZ_col ⟨0, by omega⟩ idx
    have hcomm : B_e * (K * B_Z) = K * B_e * B_Z := by
      rw [← Nat.mul_assoc, Nat.mul_comm B_e K]
    omega
  -- Step 4: Block-diagonal product yS_{0, i*k + j} = mulS1 q k y_i j
  let y_i : Fin k → Int := fun t => y ⟨0, by omega⟩ ⟨i.val * k + t.val, hblk t⟩
  let e_i : Fin k → Int := fun t => e_tilde ⟨0, by omega⟩ ⟨i.val * k + t.val, hblk t⟩
  have hyS_eq : ∀ j : Fin k, yS ⟨0, by omega⟩ ⟨i.val * k + j.val, hblk j⟩ = mulS1 q k y_i j := by
    intro j
    have hdiv_j : (i.val * k + j.val) / k = i.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod_j : (i.val * k + j.val) % k = j.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    let gfun : Nat → Int := fun idx =>
      if h : idx < n * k then y ⟨0, by omega⟩ ⟨idx, h⟩ * S1Entry q k ⟨idx % k, Nat.mod_lt idx hk⟩ j else 0
    have hcongr : yS ⟨0, by omega⟩ ⟨i.val * k + j.val, hblk j⟩ =
        sumInt (n * k) (fun idx => if idx.val / k = i.val then gfun idx.val else 0) := by
      unfold yS matMul S blockS
      apply sumInt_congr; intro idx
      have hjeq : (⟨(i.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod_j
      rw [hdiv_j, hjeq]
      by_cases h1 : idx.val / k = i.val
      · simp [h1, gfun, idx.isLt]
      · simp [h1]
    rw [hcongr, sumInt_block_collapse n k hk i.val i.isLt gfun]
    unfold mulS1
    apply sumInt_congr; intro tau
    have hlt := hblk tau
    have hm : (i.val * k + tau.val) % k = tau.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt tau.isLt]
    have hfin : (⟨(i.val * k + tau.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = tau := Fin.ext hm
    simp only [gfun, hlt, ↓reduceDIte, hfin, y_i]
  -- Step 5: Invoke single-block recovery theorem `direct_lwe_secret_recovery` on block `i`!
  have hy_i_mod : ∀ t : Fin k, y_i t % (q : Int) = (s ⟨0, by omega⟩ i * gEntry t.val + e_i t) % (q : Int) := by
    intro t
    have h0 := hy_eq ⟨0, by omega⟩ ⟨i.val * k + t.val, hblk t⟩
    unfold matAdd at h0
    rw [hsG t] at h0
    exact h0
  have he_i_bnd : ∀ t : Fin k, (e_i t).natAbs ≤ K * B_e * B_Z := fun t => he_tilde_bound ⟨i.val * k + t.val, hblk t⟩
  have hrec := direct_lwe_secret_recovery q k hq hk hq_le (s ⟨0, by omega⟩ i) y_i e_i (K * B_e * B_Z)
    hy_i_mod he_i_bnd hnoise
  have hw_fun : w_i = (fun j => centerQ q (mulS1 q k y_i j)) := by
    funext j; simp only [w_i, hyS_eq j]
  have hy0_eq : y_i ⟨0, hk⟩ = y ⟨0, by omega⟩ ⟨i.val * k, hi0⟩ := by
    simp only [y_i, Nat.add_zero]
  have he0_eq : e_i ⟨0, hk⟩ = e_tilde ⟨0, by omega⟩ ⟨i.val * k, hi0⟩ := by
    simp only [e_i, Nat.add_zero]
  rw [hw_fun, ← hy0_eq, ← he0_eq]
  exact hrec

end HintedLattice.MatrixCommitment
