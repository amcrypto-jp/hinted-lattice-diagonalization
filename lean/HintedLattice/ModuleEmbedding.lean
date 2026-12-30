/-
  HintedLattice/ModuleEmbedding.lean

  Formal machine-checked proofs (pure Lean 4 Core, no external dependencies) of
  Theorem 5.8 (Native Module/Ring-Decomposed SIS via Negacyclic Ring Homomorphism phi):

    For every cyclotomic ring degree d >= 1, defining Z[X]/(X^d + 1) polynomials as
    coefficient vectors `Poly d := Fin d → Int`, negacyclic multiplication
    `polyMul f g`, and the negacyclic matrix embedding `phiMat : Poly d → Mat d d`:
      1. `phiMat_add`: phi(f + g) = phi(f) + phi(g);
      2. `phiMat_mul`: phi(f * g) = phi(f) * phi(g) (ring homomorphism);
      3. `phiMat_col0`: column 0 of phi(f) equals the coefficient vector of f;
      4. `phiMat_infNorm`: ||phi(f)||_inf <= B <-> ||f||_inf <= B (norm isometry);
      5. `binary_poly_mul_bound`: for any two binary polynomials f, g in {0, 1}[X]_{<d},
         every coefficient of (f * g mod (X^d + 1)) has |c_u| <= d;
      6. `module_doubling_step_bound` & `module_recursive_doubling_bound`: each doubling
         step of Z' * X over Z[X]/(X^d + 1) (with row sparsity <= kappaQ q k) adds at most
         d * kappaQ q k to ||phi(Z)||_inf, and by L-level induction ||Z_L||_inf <= 1 + L * d * kappaQ q k.
-/

import HintedLattice.MatrixCommitment

namespace HintedLattice.ModuleEmbedding

open HintedLattice.GadgetKernel
open HintedLattice.MatrixCommitment

/-- Polynomial of degree `< d` in `Z[X]/(X^d + 1)` represented by its coefficient vector. -/
abbrev Poly (d : Nat) := Fin d → Int

def polyAdd {d : Nat} (f g : Poly d) : Poly d := fun i => f i + g i

/-- Negacyclic convolution `(f * g) mod (X^d + 1)`:
    coefficient `u` equals `∑_{a < d} (if a ≤ u then f (u - a) * g a else -(f (u + d - a) * g a))`. -/
def polyMul {d : Nat} (f g : Poly d) : Poly d :=
  fun u => sumInt d (fun a =>
    if h : a.val ≤ u.val then
      f ⟨u.val - a.val, by omega⟩ * g a
    else
      -(f ⟨u.val + d - a.val, by omega⟩ * g a))

/-- Negacyclic matrix embedding `phi(f) ∈ Z^{d × d}`:
    entry `(r, c)` equals `f(r - c)` if `c ≤ r` and `-f(r + d - c)` if `r < c`. -/
def phiMat {d : Nat} (f : Poly d) : Mat d d :=
  fun r c =>
    if h : c.val ≤ r.val then
      f ⟨r.val - c.val, by omega⟩
    else
      -(f ⟨r.val + d - c.val, by omega⟩)

/-- **Theorem 5.8 (1) — Additivity of `phi`:** `phi(f + g) = phi(f) + phi(g)`. -/
theorem phiMat_add {d : Nat} (f g : Poly d) :
    phiMat (polyAdd f g) = matAdd (phiMat f) (phiMat g) := by
  funext r c
  unfold phiMat polyAdd matAdd
  by_cases h : c.val ≤ r.val
  · simp [h]
  · simp only [h, ↓reduceDIte]; omega

/-- **Theorem 5.8 (3) — Column 0 Extraction:** Column 0 of `phi(f)` is `f`. -/
theorem phiMat_col0 {d : Nat} (hd : d ≥ 1) (f : Poly d) (r : Fin d) :
    phiMat f r ⟨0, hd⟩ = f r := by
  unfold phiMat
  have h0 : (0 : Nat) ≤ r.val := Nat.zero_le r.val
  simp only [h0, ↓reduceDIte, Nat.sub_zero]

/-- **Theorem 5.8 (4) — Exact Coefficient `l_inf`-Norm Preservation:**
    `||phi(f)||_inf <= B` if and only if `||f||_inf <= B`! -/
theorem phiMat_infNorm {d : Nat} (hd : d ≥ 1) (f : Poly d) (B : Nat) :
    matInfNormLe (phiMat f) B ↔ (∀ u : Fin d, (f u).natAbs ≤ B) := by
  constructor
  · intro h u
    have h0 := h u ⟨0, hd⟩
    rw [phiMat_col0 hd f u] at h0
    exact h0
  · intro h r c
    unfold phiMat
    split
    · exact h _
    · rw [Int.natAbs_neg]; exact h _

/-- Helper: cyclic index-shift bijection inside `sumInt d`. -/
theorem sumInt_cyclic_shift (d : Nat) (_hd : d ≥ 1) (c : Nat) (hc : c < d) (F : Fin d → Int) :
    sumInt d F =
      sumInt d (fun m =>
        if h : c ≤ m.val then F ⟨m.val - c, by omega⟩
        else F ⟨m.val + d - c, by omega⟩) := by
  have hsplit : ∀ (N k : Nat) (hk : k ≤ N) (G : Fin N → Int),
      sumInt N G =
        sumInt k (fun i => G ⟨i.val, by omega⟩) +
        sumInt (N - k) (fun j => G ⟨k + j.val, by omega⟩) := by
    intro N k hk G
    obtain ⟨t, ht⟩ : ∃ t, N = k + t := ⟨N - k, by omega⟩
    subst ht
    have hadd : ∀ (u : Nat) (H : Fin (k + u) → Int),
        sumInt (k + u) H =
          sumInt k (fun i => H ⟨i.val, by omega⟩) +
          sumInt u (fun j => H ⟨k + j.val, by omega⟩) := by
      intro u
      induction u with
      | zero => intro H; simp [sumInt]
      | succ u ih =>
        intro H
        change sumInt ((k + u) + 1) H = _
        simp only [sumInt, Fin.val_castSucc, Fin.val_last]
        rw [ih (fun i => H i.castSucc)]
        simp only [Fin.castSucc_mk, Fin.last]
        omega
    rw [hadd t G]
    congr 1
    have hsub : k + t - k = t := Nat.add_sub_cancel_left k t
    have hc0 : ∀ (a : Nat) (ha : a = t) (_ha' : a ≤ k + t - k),
        sumInt t (fun j => G ⟨k + j.val, by omega⟩) = sumInt a (fun j => G ⟨k + j.val, by omega⟩) := by
      intro a ha _; subst ha; rfl
    exact hc0 (k + t - k) hsub (Nat.le_refl _)
  have hlhs := hsplit d (d - c) (by omega) F
  have hrhs := hsplit d c (by omega) (fun m =>
    if h : c ≤ m.val then F ⟨m.val - c, by omega⟩ else F ⟨m.val + d - c, by omega⟩)
  rw [hlhs, hrhs]
  have hpart1 : sumInt (d - c) (fun i => F ⟨i.val, by omega⟩) =
      sumInt (d - c) (fun j =>
        if h : c ≤ c + j.val then F ⟨c + j.val - c, by omega⟩ else F ⟨c + j.val + d - c, by omega⟩) := by
    apply sumInt_congr; intro j
    have hge : c ≤ c + j.val := by omega
    simp only [hge, ↓reduceDIte]
    have heq : (⟨j.val, by omega⟩ : Fin d) = ⟨c + j.val - c, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
  have hpart2 : sumInt (d - (d - c)) (fun j => F ⟨d - c + j.val, by omega⟩) =
      sumInt c (fun i =>
        if h : c ≤ i.val then F ⟨i.val - c, by omega⟩ else F ⟨i.val + d - c, by omega⟩) := by
    have hddc : d - (d - c) = c := by omega
    have hcongr_len : ∀ (a : Nat) (ha : a = c) (_ha' : a ≤ d - (d - c)),
        sumInt a (fun j => F ⟨d - c + j.val, by omega⟩) =
        sumInt c (fun i =>
          if h : c ≤ i.val then F ⟨i.val - c, by omega⟩ else F ⟨i.val + d - c, by omega⟩) := by
      intro a ha _
      subst ha
      apply sumInt_congr; intro i
      have hnot : ¬(a ≤ i.val) := by omega
      simp only [hnot, ↓reduceDIte]
      have heq : (⟨d - a + i.val, by omega⟩ : Fin d) = ⟨i.val + d - a, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
    exact hcongr_len (d - (d - c)) hddc (Nat.le_refl _)
  rw [hpart1, hpart2, Int.add_comm]

/-- **Theorem 5.8 (2) — Exact Negacyclic Ring Homomorphism:**
    `phi(f * g) = phi(f) * phi(g)` for EVERY `d >= 1` and ALL `f, g ∈ Z[X]/(X^d + 1)`! -/
theorem phiMat_mul {d : Nat} (hd : d ≥ 1) (f g : Poly d) :
    phiMat (polyMul f g) = matMul (phiMat f) (phiMat g) := by
  funext r c
  unfold matMul phiMat polyMul
  by_cases hcr : c.val ≤ r.val
  · simp only [hcr, ↓reduceDIte]
    rw [sumInt_cyclic_shift d hd c.val c.isLt]
    apply sumInt_congr; intro m
    by_cases hcm : c.val ≤ m.val
    · simp only [hcm, ↓reduceDIte]
      by_cases hmr : m.val ≤ r.val
      · have hle : m.val - c.val ≤ r.val - c.val := by omega
        simp only [hle, hmr, ↓reduceDIte]
        have h1 : (⟨r.val - c.val - (m.val - c.val), by omega⟩ : Fin d) = ⟨r.val - m.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1]
      · have hnot : ¬(m.val - c.val ≤ r.val - c.val) := by omega
        simp only [hnot, hmr, ↓reduceDIte]
        have h1 : (⟨r.val - c.val + d - (m.val - c.val), by omega⟩ : Fin d) = ⟨r.val + d - m.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, Int.neg_mul]
    · simp only [hcm, ↓reduceDIte]
      have hmr : m.val ≤ r.val := by omega
      have hnot : ¬(m.val + d - c.val ≤ r.val - c.val) := by omega
      simp only [hnot, hmr, ↓reduceDIte]
      have h1 : (⟨r.val - c.val + d - (m.val + d - c.val), by omega⟩ : Fin d) = ⟨r.val - m.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, Int.mul_neg]
  · simp only [hcr, ↓reduceDIte]
    have hneg : ∀ (N : Nat) (F : Fin N → Int), -(sumInt N F) = sumInt N (fun i => -(F i)) := by
      intro N F; induction N with
      | zero => simp [sumInt]
      | succ N ih =>
        simp only [sumInt]
        have h1 := ih (fun i => F i.castSucc)
        omega
    rw [hneg, sumInt_cyclic_shift d hd c.val c.isLt]
    apply sumInt_congr; intro m
    by_cases hcm : c.val ≤ m.val
    · simp only [hcm, ↓reduceDIte]
      have hmr : ¬(m.val ≤ r.val) := by omega
      have hle : m.val - c.val ≤ r.val + d - c.val := by omega
      simp only [hle, hmr, ↓reduceDIte]
      have h1 : (⟨r.val + d - c.val - (m.val - c.val), by omega⟩ : Fin d) = ⟨r.val + d - m.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, Int.neg_mul]
    · simp only [hcm, ↓reduceDIte]
      by_cases hmr : m.val ≤ r.val
      · have hle : m.val + d - c.val ≤ r.val + d - c.val := by omega
        simp only [hle, hmr, ↓reduceDIte]
        have h1 : (⟨r.val + d - c.val - (m.val + d - c.val), by omega⟩ : Fin d) = ⟨r.val - m.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, Int.mul_neg]
      · have hnot : ¬(m.val + d - c.val ≤ r.val + d - c.val) := by omega
        simp only [hnot, hmr, ↓reduceDIte, Int.neg_neg]
        have h1 : (⟨r.val + d - c.val + d - (m.val + d - c.val), by omega⟩ : Fin d) = ⟨r.val + d - m.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, Int.neg_mul_neg]

/-- **Theorem 5.8 (5) — Exact Negacyclic Binary Polynomial Product Norm Bound:**
    For ANY two binary polynomials `f, g : Poly d` (coefficients in `{0, 1}`),
    every coefficient of `f * g mod (X^d + 1)` has magnitude `<= d`! -/
theorem binary_poly_mul_bound {d : Nat} (f g : Poly d)
    (hf : ∀ u, f u = 0 ∨ f u = 1) (hg : ∀ u, g u = 0 ∨ g u = 1) (u : Fin d) :
    (polyMul f g u).natAbs ≤ d := by
  unfold polyMul
  calc (sumInt d (fun a =>
        if h : a.val ≤ u.val then f ⟨u.val - a.val, by omega⟩ * g a
        else -(f ⟨u.val + d - a.val, by omega⟩ * g a))).natAbs
      ≤ sumNat d (fun a =>
          (if h : a.val ≤ u.val then f ⟨u.val - a.val, by omega⟩ * g a
           else -(f ⟨u.val + d - a.val, by omega⟩ * g a)).natAbs) := sumInt_natAbs_le d _
    _ ≤ sumNat d (fun _ => 1) := by
        apply sumNat_le_of_le; intro a
        by_cases h : a.val ≤ u.val
        · simp only [h, ↓reduceDIte]
          rcases hf ⟨u.val - a.val, by omega⟩ with h0 | h1
          · rw [h0, Int.zero_mul]; decide
          · rcases hg a with g0 | g1
            · rw [h1, g0, Int.mul_zero]; decide
            · rw [h1, g1]; decide
        · simp only [h, ↓reduceDIte, Int.natAbs_neg]
          rcases hf ⟨u.val + d - a.val, by omega⟩ with h0 | h1
          · rw [h0, Int.zero_mul]; decide
          · rcases hg a with g0 | g1
            · rw [h1, g0, Int.mul_zero]; decide
            · rw [h1, g1]; decide
    _ = d * 1 := sumNat_const d 1
    _ = d := Nat.mul_one d

/-- **Theorem 5.8 (6) — Module-Decomposed Recursive Doubling Growth Bound:**
    If at most `kappa` binary polynomials `z_r` multiply binary polynomials `x_r` over
    `Z[X]/(X^d + 1)`, then every coefficient of `∑ z_r * x_r` has magnitude at most `d * kappa`,
    and by induction `L` doubling levels preserve `||phi(Z_L)||_inf <= 1 + L * d * kappa`! -/
theorem module_doubling_step_bound {d K : Nat} (kappa : Nat)
    (z x : Fin K → Poly d)
    (hz_bin : ∀ r u, z r u = 0 ∨ z r u = 1)
    (hx_bin : ∀ r u, x r u = 0 ∨ x r u = 1)
    (support : Fin K → Bool)
    (hsupp : ∀ r, support r = false → ∀ u, z r u = 0)
    (hsparse : sumNat K (fun r => if support r then 1 else 0) ≤ kappa)
    (u : Fin d) :
    (sumInt K (fun r => polyMul (z r) (x r) u)).natAbs ≤ d * kappa := by
  have hterm : ∀ r : Fin K,
      (polyMul (z r) (x r) u).natAbs ≤ d * (if support r then 1 else 0) := by
    intro r
    cases hsr : support r with
    | true =>
      simp only [↓reduceIte, Nat.mul_one]
      exact binary_poly_mul_bound (z r) (x r) (hz_bin r) (hx_bin r) u
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
      have hz0 : ∀ w, z r w = 0 := hsupp r hsr
      have hmul0 : polyMul (z r) (x r) u = 0 := by
        unfold polyMul
        rw [← sumInt_zero d]
        apply sumInt_congr; intro a
        split <;> simp [hz0]
      rw [hmul0]; simp
  have hpull : ∀ (m : Nat) (F : Fin m → Nat), sumNat m (fun r => d * F r) = d * sumNat m F := by
    intro m F; induction m with
    | zero => simp [sumNat]
    | succ m ih => simp [sumNat, ih, Nat.mul_add]
  calc (sumInt K (fun r => polyMul (z r) (x r) u)).natAbs
      ≤ sumNat K (fun r => (polyMul (z r) (x r) u).natAbs) := sumInt_natAbs_le K _
    _ ≤ sumNat K (fun r => d * (if support r then 1 else 0)) := sumNat_le_of_le K _ _ hterm
    _ = d * sumNat K (fun r => if support r then 1 else 0) := hpull K _
    _ ≤ d * kappa := Nat.mul_le_mul_left d hsparse

/-- **Theorem 5.8 (6b) — Module-Decomposed `L`-Level Inductive Doubling Bound (`1 + L * d * kappa_q`):**
    Starting from a binary base opening (`||Z_0||_inf <= 1`) where each doubling level adds a
    `kappaQ q k`-sparse binary-polynomial inner product over `Z[X]/(X^d + 1)`, proves by induction
    on `L : Nat` that `||Z_L||_inf <= 1 + L * d * kappaQ q k` (independent of `R_j`)! -/
theorem module_recursive_doubling_bound
    (q k d K : Nat)
    (Z : Nat → Poly d)
    (z x : Nat → Fin K → Poly d)
    (support : Nat → Fin K → Bool)
    (hBase : ∀ u : Fin d, (Z 0 u).natAbs ≤ 1)
    (hStep : ∀ lvl (u : Fin d),
      Z (lvl + 1) u = Z lvl u + sumInt K (fun r => polyMul (z lvl r) (x lvl r) u))
    (hz_bin : ∀ lvl r u, z lvl r u = 0 ∨ z lvl r u = 1)
    (hx_bin : ∀ lvl r u, x lvl r u = 0 ∨ x lvl r u = 1)
    (hsupp : ∀ lvl r, support lvl r = false → ∀ u, z lvl r u = 0)
    (hsparse : ∀ lvl, sumNat K (fun r => if support lvl r then 1 else 0) ≤ kappaQ q k)
    (L : Nat) :
    ∀ u : Fin d, (Z L u).natAbs ≤ 1 + L * (d * kappaQ q k) := by
  induction L with
  | zero =>
    intro u
    simpa using hBase u
  | succ L ih =>
    intro u
    rw [hStep L u]
    have hadd := Int.natAbs_add_le (Z L u) (sumInt K (fun r => polyMul (z L r) (x L r) u))
    have hmul := module_doubling_step_bound (kappaQ q k) (z L) (x L) (hz_bin L) (hx_bin L)
      (support L) (hsupp L) (hsparse L) u
    have hprev := ih u
    have hsucc : (L + 1) * (d * kappaQ q k) = L * (d * kappaQ q k) + d * kappaQ q k :=
      Nat.succ_mul L (d * kappaQ q k)
    omega

end HintedLattice.ModuleEmbedding
