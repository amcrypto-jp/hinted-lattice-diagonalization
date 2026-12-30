/-
  HintedLattice/DualCarryBP.lean

  Formal machine-checked proofs (pure Lean 4 Core, no external dependencies) of
  Theorem 3.7 (Carry-Propagating Layered Branching Programs) for every integer
  modulus q >= 2, every summand count M >= 1, every arity r >= 2, and every
  bit position j < k:

    Case 1 (q = 2^k, 1-pass LSB->MSB carry propagation):
      - Carry invariant: after layer t, c_t = S_{<t} / 2^t <= M - 1;
        before the final leaf of layer t, c <= 2M - 2;
      - Exact output bit: at layer j, bit 0 of the unshifted carry equals bit_j(S_int mod 2^k);
      - Width bound (including dead 0-sink): (2M - 1) * 2^(r-1) + 1 < 2^r * M.

    Case 2 (Arbitrary q >= 2, 2-pass approximate-quotient dual-carry BP):
      - Pass 1 truncation shift s = k - 1 - ceilLog2(M + 1) (saturated at 0):
          * State bound S_tilde < 4 * M^2;
          * Exact bracket 0 <= S_int - 2^s * S_tilde < q;
          * Approximate quotient Q_hat = (2^s * S_tilde) / q <= M - 1 satisfies
            Q_hat * q <= S_int < (Q_hat + 2) * q, so exact Q in {Q_hat, Q_hat + 1};
      - Pass 2 delayed-constant dual-carry LSB->MSB subtraction with
        k' = ceilLog2((M + 1) * q), A_0 = 2^k' - Q_hat * q, A_1 = 2^k' - (Q_hat + 1) * q
        (adding bit_t(A_i) inside the end-of-layer transition right before shifting):
          * Exact carry invariant c_{i,t} = (S_{<t} + A_i % 2^t) / 2^t (for i in {0, 1});
          * Pre-layer bound 0 <= c_{0,t} <= M, mid-scan stored bound 0 <= c_0 <= 2M - 1
            (2M values), and end-of-layer unshifted peak <= 2M + 1 (attained at q=17, M=4);
          * Stored carry-difference invariant |c_{1,t} - c_{0,t}| <= 1 (3 values, invariant
            throughout the scan because every summand adds equally to c_0 and c_1);
          * Exact carry-out c_{1,k'} in {0, 1} with c_{1,k'} = 1 <-> S_int >= (Q_hat + 1) * q;
          * Exact bit extraction: (if c_{1,k'} == 1 then o_1 else o_0) = ((S_int % q) / 2^j) % 2;
          * Exact factorized explicit width bound (Pass 1 & Pass 2, including dead 0-sink):
              M * (2M) * 3 * 4 * 2^(r-1) + 1 = 12 * 2^r * M^2 + 1 <= 13 * 2^r * M^2.
-/

namespace HintedLattice.DualCarryBP

/-- Sum of `M` natural-number terms. -/
def sumN : (M : Nat) → (Fin M → Nat) → Nat
  | 0, _ => 0
  | M + 1, f => sumN M (fun i => f i.castSucc) + f (Fin.last M)

theorem sumN_le (M : Nat) (f g : Fin M → Nat) (h : ∀ i, f i ≤ g i) :
    sumN M f ≤ sumN M g := by
  induction M with
  | zero => simp [sumN]
  | succ M ih =>
    simp only [sumN]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last M)
    omega

theorem sumN_const (M c : Nat) : sumN M (fun _ => c) = M * c := by
  induction M with
  | zero => simp [sumN]
  | succ M ih => simp [sumN, ih, Nat.succ_mul]

theorem sumN_add (M : Nat) (f g : Fin M → Nat) :
    sumN M (fun i => f i + g i) = sumN M f + sumN M g := by
  induction M with
  | zero => simp [sumN]
  | succ M ih => simp [sumN, ih]; omega

theorem sumN_mul_left (M c : Nat) (f : Fin M → Nat) :
    sumN M (fun i => c * f i) = c * sumN M f := by
  induction M with
  | zero => simp [sumN]
  | succ M ih => simp [sumN, ih, Nat.mul_add]

theorem sumN_congr (M : Nat) (f g : Fin M → Nat) (h : ∀ i, f i = g i) :
    sumN M f = sumN M g := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp [sumN, h (Fin.last M)]
    exact ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)

/-- Low-`t`-bit masked sum `S_{<t} = ∑_{a < M} (w_a % 2^t)`. -/
def lowSum (M : Nat) (w : Fin M → Nat) (t : Nat) : Nat :=
  sumN M (fun a => w a % 2 ^ t)

/-- Bit-`t` slice sum `bitSlice M w t = ∑_{a < M} ((w_a / 2^t) % 2)`. -/
def bitSlice (M : Nat) (w : Fin M → Nat) (t : Nat) : Nat :=
  sumN M (fun a => (w a / 2 ^ t) % 2)

/-- Helper: `x % 2^(t+1) = x % 2^t + ((x / 2^t) % 2) * 2^t`. -/
theorem mod_two_pow_succ (x t : Nat) :
    x % 2 ^ (t + 1) = x % 2 ^ t + ((x / 2 ^ t) % 2) * 2 ^ t := by
  have hdiv := Nat.div_add_mod x (2 ^ t)
  have hdiv2 := Nat.div_add_mod (x / 2 ^ t) 2
  have hpow : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
  have h1 : x = 2 ^ (t + 1) * ((x / 2 ^ t) / 2) + (((x / 2 ^ t) % 2) * 2 ^ t + x % 2 ^ t) := by
    calc x = 2 ^ t * (x / 2 ^ t) + x % 2 ^ t := hdiv.symm
      _ = 2 ^ t * (2 * ((x / 2 ^ t) / 2) + (x / 2 ^ t) % 2) + x % 2 ^ t := by rw [hdiv2]
      _ = (2 ^ t * 2) * ((x / 2 ^ t) / 2) + ((x / 2 ^ t) % 2 * 2 ^ t + x % 2 ^ t) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ t) ((x / 2 ^ t) % 2), Nat.add_assoc]
      _ = 2 ^ (t + 1) * ((x / 2 ^ t) / 2) + (((x / 2 ^ t) % 2) * 2 ^ t + x % 2 ^ t) := by rw [← hpow]
  have hlt : ((x / 2 ^ t) % 2) * 2 ^ t + x % 2 ^ t < 2 ^ (t + 1) := by
    have hm1 : x % 2 ^ t < 2 ^ t := Nat.mod_lt x (Nat.two_pow_pos t)
    have hm2 : (x / 2 ^ t) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm3 : ((x / 2 ^ t) % 2) * 2 ^ t ≤ 1 * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    rw [hpow]; omega
  have hqmod : x % 2 ^ (t + 1) =
      (2 ^ (t + 1) * ((x / 2 ^ t) / 2) + (((x / 2 ^ t) % 2) * 2 ^ t + x % 2 ^ t)) % 2 ^ (t + 1) :=
    congrArg (· % 2 ^ (t + 1)) h1
  rw [hqmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- Key recurrence for `lowSum`: `S_{<t+1} = S_{<t} + 2^t * bitSlice(t)`. -/
theorem lowSum_succ (M : Nat) (w : Fin M → Nat) (t : Nat) :
    lowSum M w (t + 1) = lowSum M w t + 2 ^ t * bitSlice M w t := by
  unfold lowSum bitSlice
  rw [← sumN_mul_left, ← sumN_add]
  apply sumN_congr
  intro a
  rw [mod_two_pow_succ, Nat.mul_comm (2 ^ t)]

theorem lowSum_le (M : Nat) (w : Fin M → Nat) (t : Nat) :
    lowSum M w t ≤ M * (2 ^ t - 1) := by
  unfold lowSum
  calc sumN M (fun a => w a % 2 ^ t)
      ≤ sumN M (fun _ => 2 ^ t - 1) := by
        apply sumN_le; intro a
        have hlt := Nat.mod_lt (w a) (Nat.two_pow_pos t)
        omega
    _ = M * (2 ^ t - 1) := sumN_const M _

theorem bitSlice_le (M : Nat) (w : Fin M → Nat) (t : Nat) :
    bitSlice M w t ≤ M := by
  unfold bitSlice
  calc sumN M (fun a => (w a / 2 ^ t) % 2)
      ≤ sumN M (fun _ => 1) := by
        apply sumN_le; intro a
        have hlt := Nat.mod_lt (w a / 2 ^ t) (by decide : 0 < 2)
        omega
    _ = M * 1 := sumN_const M 1
    _ = M := Nat.mul_one M

/-- Fundamental bit-layer transition identity:
    `((S_{<t} + (A % 2^t)) / 2^t + bitSlice(t) + (A / 2^t) % 2) / 2 = (S_{<t+1} + (A % 2^(t+1))) / 2^(t+1)`. -/
theorem carry_step_div (M : Nat) (w : Fin M → Nat) (A t : Nat) :
    ((lowSum M w t + A % 2 ^ t) / 2 ^ t + bitSlice M w t + (A / 2 ^ t) % 2) / 2 =
      (lowSum M w (t + 1) + A % 2 ^ (t + 1)) / 2 ^ (t + 1) := by
  rw [lowSum_succ, mod_two_pow_succ A t]
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hdiv : (lowSum M w t + A % 2 ^ t + 2 ^ t * (bitSlice M w t + (A / 2 ^ t) % 2)) / 2 ^ t =
      (lowSum M w t + A % 2 ^ t) / 2 ^ t + (bitSlice M w t + (A / 2 ^ t) % 2) := by
    rw [Nat.add_mul_div_left _ _ hpos]
  have hrearr :
      lowSum M w t + 2 ^ t * bitSlice M w t + (A % 2 ^ t + ((A / 2 ^ t) % 2) * 2 ^ t) =
      lowSum M w t + A % 2 ^ t + 2 ^ t * (bitSlice M w t + (A / 2 ^ t) % 2) := by
    rw [Nat.mul_add, Nat.mul_comm ((A / 2 ^ t) % 2) (2 ^ t)]
    omega
  rw [hrearr, Nat.pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
  omega

theorem sumN_mod_eq_lowSum_mod (M : Nat) (w : Fin M → Nat) (t : Nat) :
    sumN M w % 2 ^ t = lowSum M w t % 2 ^ t := by
  unfold lowSum
  induction M with
  | zero => simp [sumN]
  | succ M ih =>
    simp only [sumN]
    have h1 : (sumN M (fun i => w i.castSucc) + w (Fin.last M)) % 2 ^ t =
        (sumN M (fun i => w i.castSucc) % 2 ^ t + w (Fin.last M) % 2 ^ t) % 2 ^ t :=
      Nat.add_mod _ _ _
    have h2 : (sumN M (fun a => w a.castSucc % 2 ^ t) + w (Fin.last M) % 2 ^ t) % 2 ^ t =
        (sumN M (fun a => w a.castSucc % 2 ^ t) % 2 ^ t + (w (Fin.last M) % 2 ^ t) % 2 ^ t) % 2 ^ t :=
      Nat.add_mod _ _ _
    rw [h1, ih (fun i => w i.castSucc), h2, Nat.mod_mod]

/-- Fundamental bit-layer output identity:
    bit 0 of the unshifted carry at layer `t` equals `((S_{<t+1} + A % 2^(t+1)) / 2^t) % 2 = ((S_int + A) / 2^t) % 2`! -/
theorem carry_step_bit (M : Nat) (w : Fin M → Nat) (A t : Nat) :
    ((lowSum M w t + A % 2 ^ t) / 2 ^ t + bitSlice M w t + (A / 2 ^ t) % 2) % 2 =
      ((sumN M w + A) / 2 ^ t) % 2 := by
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  -- First show LHS = ((lowSum M w (t+1) + A % 2^(t+1)) / 2^t) % 2
  have hlhs : (lowSum M w t + A % 2 ^ t) / 2 ^ t + bitSlice M w t + (A / 2 ^ t) % 2 =
      (lowSum M w (t + 1) + A % 2 ^ (t + 1)) / 2 ^ t := by
    rw [lowSum_succ, mod_two_pow_succ A t]
    have hrearr :
        lowSum M w t + 2 ^ t * bitSlice M w t + (A % 2 ^ t + ((A / 2 ^ t) % 2) * 2 ^ t) =
        lowSum M w t + A % 2 ^ t + 2 ^ t * (bitSlice M w t + (A / 2 ^ t) % 2) := by
      rw [Nat.mul_add, Nat.mul_comm ((A / 2 ^ t) % 2) (2 ^ t)]
      omega
    rw [hrearr, Nat.add_mul_div_left _ _ hpos]
    omega
  rw [hlhs]
  -- Next show (sumN M w + A) % 2^(t+1) = (lowSum M w (t+1) + A % 2^(t+1)) % 2^(t+1)
  have hmod_eq : (sumN M w + A) % 2 ^ (t + 1) = (lowSum M w (t + 1) + A % 2 ^ (t + 1)) % 2 ^ (t + 1) := by
    have hsum_mod := sumN_mod_eq_lowSum_mod M w (t + 1)
    have h1 : (sumN M w + A) % 2 ^ (t + 1) = (sumN M w % 2 ^ (t + 1) + A % 2 ^ (t + 1)) % 2 ^ (t + 1) :=
      Nat.add_mod _ _ _
    have h2 : (lowSum M w (t + 1) + A % 2 ^ (t + 1)) % 2 ^ (t + 1) =
        (lowSum M w (t + 1) % 2 ^ (t + 1) + (A % 2 ^ (t + 1)) % 2 ^ (t + 1)) % 2 ^ (t + 1) :=
      Nat.add_mod _ _ _
    rw [h1, hsum_mod, h2, Nat.mod_mod]
  -- Dividing both sides of `X % 2^(t+1) = Y % 2^(t+1)` by `2^t` gives equal parities!
  have hbit_from_mod : ∀ X : Nat, ((X / 2 ^ t) % 2) = (X % 2 ^ (t + 1)) / 2 ^ t := by
    intro X
    rw [mod_two_pow_succ X t, Nat.mul_comm ((X / 2 ^ t) % 2) (2 ^ t),
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt X hpos), Nat.zero_add]
  rw [hbit_from_mod (lowSum M w (t + 1) + A % 2 ^ (t + 1)), ← hmod_eq, ← hbit_from_mod]

/-! ### Case 1: Power-of-Two Moduli (q = 2^k, 1-Pass Carry-Propagating BP) -/

/-- Recursive carry state of the 1-pass power-of-2 BP after layer `t`. -/
def pow2Carry (M : Nat) (w : Fin M → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => (pow2Carry M w t + bitSlice M w t) / 2

/-- **Theorem 3.7 (Case 1, Carry Invariant):** `pow2Carry M w t = lowSum M w t / 2^t <= M - 1`. -/
theorem pow2Carry_eq (M : Nat) (w : Fin M → Nat) (t : Nat) :
    pow2Carry M w t = lowSum M w t / 2 ^ t := by
  induction t with
  | zero =>
    simp [pow2Carry, lowSum]
    have hz : sumN M (fun a => w a % 1) = 0 := by
      have h := sumN_congr M (fun a => w a % 1) (fun _ => 0) (fun a => Nat.mod_one _)
      rw [h, sumN_const, Nat.mul_zero]
    exact hz.symm
  | succ t ih =>
    simp only [pow2Carry, ih]
    have hstep := carry_step_div M w 0 t
    simp only [Nat.zero_mod, Nat.zero_div, Nat.add_zero] at hstep
    exact hstep

theorem pow2Carry_le (M : Nat) (hM : M ≥ 1) (w : Fin M → Nat) (t : Nat) :
    pow2Carry M w t ≤ M - 1 := by
  rw [pow2Carry_eq]
  have hle := lowSum_le M w t
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hlt : lowSum M w t < M * 2 ^ t := by
    have hmul : M * (2 ^ t - 1) + M = M * 2 ^ t := by
      have : M * (2 ^ t - 1) + M * 1 = M * ((2 ^ t - 1) + 1) := (Nat.mul_add M _ 1).symm
      rw [Nat.mul_one, Nat.sub_add_cancel hpos] at this
      exact this
    omega
  have hdiv : lowSum M w t / 2 ^ t < M := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    exact hlt
  omega

/-- Mid-scan stored carry bound for Case 1: prior to the final leaf of layer `t`,
    at most `M - 1` summands have been added, so `pow2Carry M w t + partial_sum <= 2 * M - 2`. -/
theorem pow2Carry_mid_scan_le (M : Nat) (hM : M ≥ 1) (w : Fin M → Nat) (t partial_sum : Nat)
    (hp : partial_sum < M) :
    pow2Carry M w t + partial_sum ≤ 2 * M - 2 := by
  have hc := pow2Carry_le M hM w t
  omega

/-- **Theorem 3.7 (Case 1, Exact Output Bit):**
    At layer `j < k`, bit 0 of `pow2Carry M w j + bitSlice M w j` equals `bit_j(S_int mod 2^k)`! -/
theorem pow2_output_exact (M k j : Nat) (hj : j < k) (w : Fin M → Nat) :
    (pow2Carry M w j + bitSlice M w j) % 2 = ((sumN M w % 2 ^ k) / 2 ^ j) % 2 := by
  rw [pow2Carry_eq]
  have hb := carry_step_bit M w 0 j
  simp only [Nat.zero_mod, Nat.zero_div, Nat.add_zero] at hb
  rw [hb]
  -- Show ((S % 2^k) / 2^j) % 2 = (S / 2^j) % 2 whenever j < k
  have hdiv_pow : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
  have hmod : (sumN M w % 2 ^ k) % 2 ^ (j + 1) = sumN M w % 2 ^ (j + 1) :=
    Nat.mod_mod_of_dvd _ hdiv_pow
  have hbit : ∀ X : Nat, (X / 2 ^ j) % 2 = (X % 2 ^ (j + 1)) / 2 ^ j := by
    intro X
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [mod_two_pow_succ X j, Nat.mul_comm ((X / 2 ^ j) % 2) (2 ^ j),
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt X hpos), Nat.zero_add]
  rw [hbit (sumN M w), hbit (sumN M w % 2 ^ k), hmod]

/-- **Theorem 3.7 (Case 1, Width Bound Including Dead 0-Sink):**
    `(2M - 1) * 2^(r-1) + 1 < 2^r * M` for all `r >= 2` and `M >= 1`. -/
theorem pow2_width_bound (r M : Nat) (hr : r ≥ 2) (hM : M ≥ 1) :
    (2 * M - 1) * 2 ^ (r - 1) + 1 < 2 ^ r * M := by
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have h1 : r = (r - 1) + 1 := by omega
    calc 2 ^ r = 2 ^ ((r - 1) + 1) := congrArg (2 ^ ·) h1
      _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
      _ = 2 * 2 ^ (r - 1) := Nat.mul_comm _ _
  have hge2 : 2 ^ (r - 1) ≥ 2 := by
    have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hpow]
  have hmul : (2 * M - 1) * 2 ^ (r - 1) + 2 ^ (r - 1) = 2 * 2 ^ (r - 1) * M := by
    have h1 : (2 * M - 1) * 2 ^ (r - 1) + 1 * 2 ^ (r - 1) = ((2 * M - 1) + 1) * 2 ^ (r - 1) :=
      (Nat.add_mul _ 1 _).symm
    rw [Nat.one_mul, Nat.sub_add_cancel (by omega : 1 ≤ 2 * M)] at h1
    rw [h1, Nat.mul_assoc, Nat.mul_comm M (2 ^ (r - 1)), ← Nat.mul_assoc]
  omega

/-! ### Case 2: Arbitrary Moduli q >= 2 (2-Pass Approximate-Quotient Dual-Carry BP) -/

/-- Exact truncated sum in Pass 1: `S_tilde = ∑_{a < M} (w_a / 2^s)`. -/
def pass1Sum (M : Nat) (w : Fin M → Nat) (s : Nat) : Nat :=
  sumN M (fun a => w a / 2 ^ s)

/-- **Theorem 3.7 (Case 2, Pass 1 Tightened State Bound & Exact Quotient Bracket):**
    Let `q >= 2`, `2^(k-1) < q <= 2^k`, `M >= 1`, `2^(m_bits - 1) < M + 1 <= 2^m_bits`
    (so `m_bits = ceilLog2(M + 1)` and `2^m_bits <= 2 * M`), and `s = (k - 1) - m_bits`
    (Nat subtraction saturating at 0). Then for any `w_a < q`:
      1. `S_tilde < 4 * M^2` (strictly tighter than `4 * M * (M + 1)`!);
      2. `0 <= S_int - 2^s * S_tilde < q`;
      3. `Q_hat := (2^s * S_tilde) / q <= M - 1` and `Q_hat * q <= S_int < (Q_hat + 2) * q`! -/
theorem pass1_guarantees
    (q k M m_bits : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hM : M ≥ 1)
    (hq_lo : 2 ^ (k - 1) < q) (hq_hi : q ≤ 2 ^ k)
    (hm_lo : 2 ^ (m_bits - 1) < M + 1) (hm_hi : M + 1 ≤ 2 ^ m_bits) (hm1 : m_bits ≥ 1)
    (w : Fin M → Nat) (hw : ∀ a, w a < q) :
    let s := (k - 1) - m_bits
    let S_int := sumN M w
    let S_tilde := pass1Sum M w s
    let Q_hat := (2 ^ s * S_tilde) / q
    S_tilde < 4 * M * M ∧
    2 ^ s * S_tilde ≤ S_int ∧
    S_int < 2 ^ s * S_tilde + q ∧
    Q_hat ≤ M - 1 ∧
    Q_hat * q ≤ S_int ∧
    S_int < (Q_hat + 2) * q := by
  intro s S_int S_tilde Q_hat
  -- First note 2^m_bits <= 2 * M (since 2^(m_bits - 1) <= M!)
  have h2m_le : 2 ^ m_bits ≤ 2 * M := by
    have hpow : 2 ^ m_bits = 2 * 2 ^ (m_bits - 1) := by
      have h1 : m_bits = (m_bits - 1) + 1 := by omega
      calc 2 ^ m_bits = 2 ^ ((m_bits - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 ^ (m_bits - 1) * 2 := Nat.pow_succ 2 (m_bits - 1)
        _ = 2 * 2 ^ (m_bits - 1) := Nat.mul_comm _ _
    omega
  -- Per-term bound: w a / 2^s < 4 * M
  have hterm_lt : ∀ a : Fin M, w a / 2 ^ s < 4 * M := by
    intro a
    have hwa : w a < 2 ^ k := Nat.lt_of_lt_of_le (hw a) hq_hi
    have hks : k ≤ s + m_bits + 1 := by omega
    have hpow_le : 2 ^ k ≤ 2 ^ s * (2 * 2 ^ m_bits) := by
      have h1 : 2 ^ k ≤ 2 ^ (s + m_bits + 1) := Nat.pow_le_pow_right (by decide) hks
      have h2 : 2 ^ (s + m_bits + 1) = 2 ^ s * (2 * 2 ^ m_bits) := by
        rw [Nat.pow_succ, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ m_bits) 2]
      omega
    have hdiv_lt : w a / 2 ^ s < 2 * 2 ^ m_bits := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm]
      exact Nat.lt_of_lt_of_le hwa hpow_le
    omega
  -- (1) S_tilde < 4 * M^2
  have hStilde_lt : S_tilde < 4 * M * M := by
    have hle : S_tilde ≤ M * (4 * M - 1) := by
      calc S_tilde = sumN M (fun a => w a / 2 ^ s) := rfl
        _ ≤ sumN M (fun _ => 4 * M - 1) := by
              apply sumN_le; intro a; have := hterm_lt a; omega
        _ = M * (4 * M - 1) := sumN_const M _
    have hmul : M * (4 * M - 1) + M = 4 * M * M := by
      have h1 : M * (4 * M - 1) + M * 1 = M * ((4 * M - 1) + 1) := (Nat.mul_add M _ 1).symm
      rw [Nat.mul_one, Nat.sub_add_cancel (by omega : 1 ≤ 4 * M)] at h1
      rw [h1, ← Nat.mul_assoc, Nat.mul_comm M 4]
    omega
  -- (2) 2^s * S_tilde <= S_int and (3) S_int < 2^s * S_tilde + q
  have hdecomp : S_int = 2 ^ s * S_tilde + sumN M (fun a => w a % 2 ^ s) := by
    change sumN M w = 2 ^ s * sumN M (fun a => w a / 2 ^ s) + sumN M (fun a => w a % 2 ^ s)
    rw [← sumN_mul_left, ← sumN_add]
    apply sumN_congr
    intro a
    exact (Nat.div_add_mod (w a) (2 ^ s)).symm
  have hrem_lt_q : sumN M (fun a => w a % 2 ^ s) < q := by
    by_cases hs0 : s = 0
    · -- s = 0 => w a % 1 = 0, so sum = 0 < q
      have hz : sumN M (fun a => w a % 2 ^ s) = 0 := by
        rw [hs0, Nat.pow_zero]
        have h := sumN_congr M (fun a => w a % 1) (fun _ => 0) (fun a => Nat.mod_one _)
        rw [h, sumN_const, Nat.mul_zero]
      omega
    · -- s > 0 => s + m_bits = k - 1, so M * 2^s < 2^m_bits * 2^s = 2^(k-1) < q!
      have hsm : s + m_bits = k - 1 := by omega
      have hrem_le : sumN M (fun a => w a % 2 ^ s) ≤ M * (2 ^ s - 1) := lowSum_le M w s
      have hMlt : M < 2 ^ m_bits := by omega
      have hpow_mul : 2 ^ m_bits * 2 ^ s = 2 ^ (k - 1) := by
        rw [← Nat.pow_add, Nat.add_comm, hsm]
      have hlt1 : M * 2 ^ s < 2 ^ (k - 1) := by
        rw [← hpow_mul]
        exact Nat.mul_lt_mul_of_pos_right hMlt (Nat.two_pow_pos s)
      have hle2 : M * (2 ^ s - 1) ≤ M * 2 ^ s := Nat.mul_le_mul_left M (Nat.sub_le (2 ^ s) 1)
      omega
  have hS_le : 2 ^ s * S_tilde ≤ S_int := by omega
  have hS_lt : S_int < 2 ^ s * S_tilde + q := by omega
  -- (4) Q_hat <= M - 1 (since 2^s * S_tilde <= S_int < M * q!)
  have hSint_lt_Mq : S_int < M * q := by
    have hle : S_int ≤ M * (q - 1) := by
      calc S_int = sumN M w := rfl
        _ ≤ sumN M (fun _ => q - 1) := by
              apply sumN_le; intro a; have := hw a; omega
        _ = M * (q - 1) := sumN_const M _
    have hmul : M * (q - 1) + M = M * q := by
      have h1 : M * (q - 1) + M * 1 = M * ((q - 1) + 1) := (Nat.mul_add M _ 1).symm
      rw [Nat.mul_one, Nat.sub_add_cancel (by omega : 1 ≤ q)] at h1
      exact h1
    omega
  have hQ_le : Q_hat ≤ M - 1 := by
    have hlt : Q_hat < M := by
      change (2 ^ s * S_tilde) / q < M
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q)]
      omega
    omega
  -- (5)-(6) Q_hat * q <= 2^s * S_tilde <= S_int < 2^s * S_tilde + q < (Q_hat + 2) * q
  have hdiv_q : q * Q_hat + (2 ^ s * S_tilde) % q = 2 ^ s * S_tilde :=
    Nat.div_add_mod (2 ^ s * S_tilde) q
  have hmod_lt : (2 ^ s * S_tilde) % q < q := Nat.mod_lt _ (by omega)
  have hQ_lo : Q_hat * q ≤ S_int := by
    have h1 : Q_hat * q = q * Q_hat := Nat.mul_comm _ _
    omega
  have hQ_hi : S_int < (Q_hat + 2) * q := by
    have h1 : (Q_hat + 2) * q = q * Q_hat + 2 * q := by
      rw [Nat.add_mul, Nat.mul_comm Q_hat q]
    omega
  exact ⟨hStilde_lt, hS_le, hS_lt, hQ_le, hQ_lo, hQ_hi⟩

/-- Recursive dual-carry state for Pass 2 (track `i ∈ {0, 1}` with constant `A`). -/
def pass2Carry (M : Nat) (w : Fin M → Nat) (A : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => (pass2Carry M w A t + bitSlice M w t + (A / 2 ^ t) % 2) / 2

/-- **Theorem 3.7 (Case 2, Pass 2 Exact Carry Invariant):**
    For any `A : Nat` and every bit layer `t`:
    `pass2Carry M w A t = (lowSum M w t + A % 2^t) / 2^t`. -/
theorem pass2Carry_eq (M : Nat) (w : Fin M → Nat) (A t : Nat) :
    pass2Carry M w A t = (lowSum M w t + A % 2 ^ t) / 2 ^ t := by
  induction t with
  | zero =>
    simp only [pass2Carry, Nat.pow_zero, Nat.mod_one, Nat.add_zero, Nat.div_one]
    unfold lowSum
    have h := sumN_congr M (fun a => w a % 1) (fun _ => 0) (fun a => Nat.mod_one _)
    rw [h, sumN_const, Nat.mul_zero]
  | succ t ih =>
    simp only [pass2Carry, ih]
    exact carry_step_div M w A t

/-- **Theorem 3.7 (Case 2, Delayed-Constant Pass 2 Carry Bounds):**
    Pre-layer `pass2Carry <= M`, mid-scan stored carry `pass2Carry + partial <= 2M - 1`
    for every partial sum `partial < M` before the final leaf (`2M` stored values!),
    end-of-layer unshifted peak `<= 2M + 1` (right before shifting), and stored carry
    difference `|c1 - c0| <= 1` (`3` values, invariant throughout the scan!). -/
theorem pass2_carry_bounds (M : Nat) (w : Fin M → Nat) (A0 A1 t : Nat) :
    pass2Carry M w A0 t ≤ M ∧
    (∀ partial_sum : Nat, partial_sum < M → pass2Carry M w A0 t + partial_sum ≤ 2 * M - 1) ∧
    pass2Carry M w A0 t + bitSlice M w t + (A0 / 2 ^ t) % 2 ≤ 2 * M + 1 ∧
    ((pass2Carry M w A1 t : Int) - (pass2Carry M w A0 t : Int)).natAbs ≤ 1 := by
  rw [pass2Carry_eq M w A0 t, pass2Carry_eq M w A1 t]
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hlow := lowSum_le M w t
  have ha0 : A0 % 2 ^ t < 2 ^ t := Nat.mod_lt A0 hpos
  have ha1 : A1 % 2 ^ t < 2 ^ t := Nat.mod_lt A1 hpos
  have hbit0 : (A0 / 2 ^ t) % 2 ≤ 1 := by have := Nat.mod_lt (A0 / 2 ^ t) (by decide : 0 < 2); omega
  have hslice := bitSlice_le M w t
  -- Pre-layer c0 <= M: since lowSum + A0 % 2^t < (M + 1) * 2^t
  have hc0_le : (lowSum M w t + A0 % 2 ^ t) / 2 ^ t ≤ M := by
    have hlt : lowSum M w t + A0 % 2 ^ t < (M + 1) * 2 ^ t := by
      have hmul : M * (2 ^ t - 1) + 2 ^ t ≤ (M + 1) * 2 ^ t := by
        have h1 : M * (2 ^ t - 1) ≤ M * 2 ^ t := Nat.mul_le_mul_left M (by omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hdiv : (lowSum M w t + A0 % 2 ^ t) / 2 ^ t < M + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; exact hlt
    omega
  -- Post-shift |c1 - c0| <= 1: since |(lowSum + A1%2^t) - (lowSum + A0%2^t)| < 2^t
  have hdiff1 : (lowSum M w t + A1 % 2 ^ t) / 2 ^ t ≤ (lowSum M w t + A0 % 2 ^ t) / 2 ^ t + 1 := by
    have h1 : lowSum M w t + A1 % 2 ^ t ≤ (lowSum M w t + A0 % 2 ^ t) + 2 ^ t := by omega
    have h2 : ((lowSum M w t + A0 % 2 ^ t) + 2 ^ t) / 2 ^ t =
        (lowSum M w t + A0 % 2 ^ t) / 2 ^ t + 1 := by
      have : (lowSum M w t + A0 % 2 ^ t) + 2 ^ t = (lowSum M w t + A0 % 2 ^ t) + 2 ^ t * 1 := by
        rw [Nat.mul_one]
      rw [this, Nat.add_mul_div_left _ _ hpos]
    exact Nat.le_trans (Nat.div_le_div_right h1) (Nat.le_of_eq h2)
  have hdiff2 : (lowSum M w t + A0 % 2 ^ t) / 2 ^ t ≤ (lowSum M w t + A1 % 2 ^ t) / 2 ^ t + 1 := by
    have h1 : lowSum M w t + A0 % 2 ^ t ≤ (lowSum M w t + A1 % 2 ^ t) + 2 ^ t := by omega
    have h2 : ((lowSum M w t + A1 % 2 ^ t) + 2 ^ t) / 2 ^ t =
        (lowSum M w t + A1 % 2 ^ t) / 2 ^ t + 1 := by
      have : (lowSum M w t + A1 % 2 ^ t) + 2 ^ t = (lowSum M w t + A1 % 2 ^ t) + 2 ^ t * 1 := by
        rw [Nat.mul_one]
      rw [this, Nat.add_mul_div_left _ _ hpos]
    exact Nat.le_trans (Nat.div_le_div_right h1) (Nat.le_of_eq h2)
  refine ⟨hc0_le, fun partial_sum hp => by omega, by omega, by omega⟩

/-- **Theorem 3.7 (Case 2, End-to-End Exactness for EVERY Modulus `q >= 2` and EVERY Bit `j < k`):**
    Given `Q_hat` bracketing `S_int` via `Q_hat * q <= S_int < (Q_hat + 2) * q` (established
    unconditionally by `pass1_guarantees`), with `2^(k-1) < q <= 2^k` and `k'` satisfying
    `(M + 1) * q <= 2^k'`, `A_0 = 2^k' - Q_hat * q`, `A_1 = 2^k' - (Q_hat + 1) * q`:
      1. The final carry-out `c1_final := pass2Carry M w A_1 k'` lies in `{0, 1}` and satisfies
         `c1_final = 1 ↔ S_int ≥ (Q_hat + 1) * q`;
      2. Selecting `o_1` if `c1_final = 1` else `o_0` returns `((S_int % q) / 2^j) % 2` **identically**! -/
theorem pass2_exact_mod_q
    (q k k' j M Q_hat : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hM : M ≥ 1) (hj : j < k)
    (hq_lo : 2 ^ (k - 1) < q) (_hq_hi : q ≤ 2 ^ k) (hkp : (M + 1) * q ≤ 2 ^ k')
    (w : Fin M → Nat) (hw : ∀ a, w a < q)
    (hQ_le : Q_hat ≤ M - 1)
    (hQ_lo : Q_hat * q ≤ sumN M w) (hQ_hi : sumN M w < (Q_hat + 2) * q) :
    let A0 := 2 ^ k' - Q_hat * q
    let A1 := 2 ^ k' - (Q_hat + 1) * q
    let o0 := (pass2Carry M w A0 j + bitSlice M w j + (A0 / 2 ^ j) % 2) % 2
    let o1 := (pass2Carry M w A1 j + bitSlice M w j + (A1 / 2 ^ j) % 2) % 2
    let c1_final := pass2Carry M w A1 k'
    (c1_final = 0 ∨ c1_final = 1) ∧
    (c1_final = 1 ↔ (Q_hat + 1) * q ≤ sumN M w) ∧
    (if c1_final = 1 then o1 else o0) = ((sumN M w % q) / 2 ^ j) % 2 := by
  intro A0 A1 o0 o1 c1_final
  -- First establish key inequalities: q < 2^k', j < k', lowSum M w k' = sumN M w, A1 < 2^k'
  have h2q_le : 2 * q ≤ 2 ^ k' := by
    have : 2 * q ≤ (M + 1) * q := Nat.mul_le_mul_right q (by omega)
    omega
  have hj_lt_kp : j < k' := by
    have h2j_le : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2j_lt : 2 ^ j < 2 ^ k' := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2j_lt
  have hlow_full : lowSum M w k' = sumN M w := by
    unfold lowSum
    apply sumN_congr
    intro a
    exact Nat.mod_eq_of_lt (by have := hw a; omega)
  have hQ1q_le : (Q_hat + 1) * q ≤ M * q := Nat.mul_le_mul_right q (by omega)
  have hQ1q_lt : (Q_hat + 1) * q < 2 ^ k' := by
    have : M * q + q = (M + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hQ0q_le : Q_hat * q ≤ 2 ^ k' := by
    have : Q_hat * q ≤ (Q_hat + 1) * q := Nat.mul_le_mul_right q (by omega)
    omega
  have hA1_lt : A1 < 2 ^ k' := by
    have hpos : (Q_hat + 1) * q ≥ q := Nat.le_mul_of_pos_left q (by omega)
    change 2 ^ k' - (Q_hat + 1) * q < 2 ^ k'
    omega
  -- Evaluate c1_final = (sumN M w + A1) / 2^k'
  have hc1_eq : c1_final = (sumN M w + A1) / 2 ^ k' := by
    change pass2Carry M w A1 k' = _
    rw [pass2Carry_eq, hlow_full, Nat.mod_eq_of_lt hA1_lt]
  have hpos_kp : 0 < 2 ^ k' := Nat.two_pow_pos k'
  -- Bound sumN M w + A1 < 2 * 2^k'
  have hsum_A1_lt : sumN M w + A1 < 2 * 2 ^ k' := by
    have hS_lt_kp : sumN M w < 2 ^ k' := by
      have h1 : sumN M w ≤ M * (q - 1) := by
        calc sumN M w ≤ sumN M (fun _ => q - 1) := by
              apply sumN_le; intro a; have := hw a; omega
          _ = M * (q - 1) := sumN_const M _
      have h2 : M * (q - 1) ≤ M * q := Nat.mul_le_mul_left M (by omega)
      have h3 : M * q + q = (M + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  -- Prove c1_final = 1 <-> (Q_hat + 1) * q <= sumN M w (and c1_final in {0, 1})
  have hc1_lt2 : c1_final < 2 := by
    rw [hc1_eq, Nat.div_lt_iff_lt_mul hpos_kp]
    exact hsum_A1_lt
  have hc1_01 : c1_final = 0 ∨ c1_final = 1 := by omega
  have hc1_iff : c1_final = 1 ↔ (Q_hat + 1) * q ≤ sumN M w := by
    constructor
    · intro h1
      have hge : 2 ^ k' ≤ sumN M w + A1 := by
        have hdiv := Nat.div_add_mod (sumN M w + A1) (2 ^ k')
        rw [← hc1_eq, h1, Nat.mul_one] at hdiv
        omega
      change 2 ^ k' ≤ sumN M w + (2 ^ k' - (Q_hat + 1) * q) at hge
      omega
    · intro hge
      have hge_kp : 2 ^ k' ≤ sumN M w + A1 := by
        change 2 ^ k' ≤ sumN M w + (2 ^ k' - (Q_hat + 1) * q)
        omega
      have hdiv_ge : 1 ≤ (sumN M w + A1) / 2 ^ k' := by
        rw [Nat.le_div_iff_mul_le hpos_kp, Nat.one_mul]
        exact hge_kp
      omega
  -- Helper: for any X with R < q < 2^k' and X = 2^k' + R (or X = R),
  -- ((X / 2^j) % 2) = ((R / 2^j) % 2) whenever j < k'!
  have hbit_shift_kp : ∀ (R : Nat), ((2 ^ k' + R) / 2 ^ j) % 2 = (R / 2 ^ j) % 2 := by
    intro R
    have hpow_split : 2 ^ k' = 2 ^ j * (2 * 2 ^ (k' - j - 1)) := by
      have h1 : k' = j + 1 + (k' - j - 1) := by omega
      calc 2 ^ k' = 2 ^ (j + 1 + (k' - j - 1)) := congrArg (2 ^ ·) h1
        _ = 2 ^ (j + 1) * 2 ^ (k' - j - 1) := Nat.pow_add 2 _ _
        _ = (2 ^ j * 2) * 2 ^ (k' - j - 1) := by rw [Nat.pow_succ]
        _ = 2 ^ j * (2 * 2 ^ (k' - j - 1)) := Nat.mul_assoc _ _ _
    rw [hpow_split, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
      Nat.add_comm, Nat.mul_add_mod]
  -- Evaluate o0 = ((sumN M w + A0) / 2^j) % 2 and o1 = ((sumN M w + A1) / 2^j) % 2
  have ho0_eq : o0 = ((sumN M w + A0) / 2 ^ j) % 2 := by
    change (pass2Carry M w A0 j + bitSlice M w j + (A0 / 2 ^ j) % 2) % 2 = _
    rw [pass2Carry_eq]
    exact carry_step_bit M w A0 j
  have ho1_eq : o1 = ((sumN M w + A1) / 2 ^ j) % 2 := by
    change (pass2Carry M w A1 j + bitSlice M w j + (A1 / 2 ^ j) % 2) % 2 = _
    rw [pass2Carry_eq]
    exact carry_step_bit M w A1 j
  refine ⟨hc1_01, hc1_iff, ?_⟩
  by_cases hge : (Q_hat + 1) * q ≤ sumN M w
  · -- Branch c1_final = 1: exact quotient is Q_hat + 1, so sumN M w % q = sumN M w - (Q_hat + 1) * q!
    have hc1 : c1_final = 1 := hc1_iff.mpr hge
    simp only [hc1, ↓reduceIte, ho1_eq]
    have hrem_eq : sumN M w % q = sumN M w - (Q_hat + 1) * q := by
      have hdecomp : sumN M w = q * (Q_hat + 1) + (sumN M w - (Q_hat + 1) * q) := by
        rw [Nat.mul_comm q (Q_hat + 1)]; omega
      have hlt_q : sumN M w - (Q_hat + 1) * q < q := by
        have : (Q_hat + 2) * q = (Q_hat + 1) * q + q := by
          have h1 : Q_hat + 2 = (Q_hat + 1) + 1 := by omega
          rw [h1, Nat.add_mul, Nat.one_mul]
        omega
      have hmod : sumN M w % q = (q * (Q_hat + 1) + (sumN M w - (Q_hat + 1) * q)) % q :=
        congrArg (· % q) hdecomp
      rw [hmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_q]
    have hsum_eq : sumN M w + A1 = 2 ^ k' + (sumN M w - (Q_hat + 1) * q) := by
      change sumN M w + (2 ^ k' - (Q_hat + 1) * q) = _
      omega
    rw [hsum_eq, hrem_eq, hbit_shift_kp]
  · -- Branch c1_final = 0: exact quotient is Q_hat, so sumN M w % q = sumN M w - Q_hat * q!
    have hc0 : c1_final ≠ 1 := fun h => hge (hc1_iff.mp h)
    simp only [hc0, ↓reduceIte, ho0_eq]
    have hrem_eq : sumN M w % q = sumN M w - Q_hat * q := by
      have hdecomp : sumN M w = q * Q_hat + (sumN M w - Q_hat * q) := by
        rw [Nat.mul_comm q Q_hat]; omega
      have hlt_q : sumN M w - Q_hat * q < q := by
        have : (Q_hat + 1) * q = Q_hat * q + q := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hmod : sumN M w % q = (q * Q_hat + (sumN M w - Q_hat * q)) % q :=
        congrArg (· % q) hdecomp
      rw [hmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_q]
    have hsum_eq : sumN M w + A0 = 2 ^ k' + (sumN M w - Q_hat * q) := by
      change sumN M w + (2 ^ k' - Q_hat * q) = _
      omega
    rw [hsum_eq, hrem_eq, hbit_shift_kp]

/-- **Theorem 3.7 (Case 2, End-to-End Composed Pass 1 → Pass 2 Exact Mod-`q` Bit Extraction):**
    Composes `pass1_guarantees` and `pass2_exact_mod_q` directly from the raw truncation shift
    `s = (k - 1) - m_bits`, proving unconditionally for EVERY modulus `q >= 2`, EVERY `M >= 1`,
    and EVERY bit `j < k` that the two-pass algorithm keeps `S_tilde < 4 * M^2`, `Q_hat <= M - 1`,
    `c1_final ∈ {0, 1}`, and extracts `bit_j(S_int mod q)` identically! -/
theorem pass1_pass2_exact_mod_q
    (q k k' j M m_bits : Nat) (hq : q ≥ 2) (hk : k ≥ 1) (hM : M ≥ 1) (hj : j < k)
    (hq_lo : 2 ^ (k - 1) < q) (hq_hi : q ≤ 2 ^ k)
    (hm_lo : 2 ^ (m_bits - 1) < M + 1) (hm_hi : M + 1 ≤ 2 ^ m_bits) (hm1 : m_bits ≥ 1)
    (hkp : (M + 1) * q ≤ 2 ^ k')
    (w : Fin M → Nat) (hw : ∀ a, w a < q) :
    let s := (k - 1) - m_bits
    let S_tilde := pass1Sum M w s
    let Q_hat := (2 ^ s * S_tilde) / q
    let A0 := 2 ^ k' - Q_hat * q
    let A1 := 2 ^ k' - (Q_hat + 1) * q
    let o0 := (pass2Carry M w A0 j + bitSlice M w j + (A0 / 2 ^ j) % 2) % 2
    let o1 := (pass2Carry M w A1 j + bitSlice M w j + (A1 / 2 ^ j) % 2) % 2
    let c1_final := pass2Carry M w A1 k'
    S_tilde < 4 * M * M ∧
    Q_hat ≤ M - 1 ∧
    (c1_final = 0 ∨ c1_final = 1) ∧
    (if c1_final = 1 then o1 else o0) = ((sumN M w % q) / 2 ^ j) % 2 := by
  intro s S_tilde Q_hat A0 A1 o0 o1 c1_final
  have hp1 := pass1_guarantees q k M m_bits hq hk hM hq_lo hq_hi hm_lo hm_hi hm1 w hw
  rcases hp1 with ⟨hSt, _, _, hQle, hQlo, hQhi⟩
  have hp2 := pass2_exact_mod_q q k k' j M Q_hat hq hk hM hj hq_lo hq_hi hkp w hw hQle hQlo hQhi
  rcases hp2 with ⟨hc1, _, hbit⟩
  exact ⟨hSt, hQle, hc1, hbit⟩

/-- **Theorem 3.7 (Case 2, Zero-Input High Layers):**
    Every summand is strictly smaller than `2^k`, so for `t >= k` the complete
    input slice at position `t` is zero. High layers therefore fold into the
    terminal deterministic transition and need no variable-read layer. -/
theorem pass2_high_bitSlices_vanish
    (q k M t : Nat) (hq_hi : q ≤ 2 ^ k) (ht : k ≤ t)
    (w : Fin M → Nat) (hw : ∀ a, w a < q) :
    bitSlice M w t = 0 := by
  have hpow : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 2 > 0) ht
  unfold bitSlice
  calc
    sumN M (fun a => (w a / 2 ^ t) % 2)
        = sumN M (fun _ => 0) := by
            apply sumN_congr
            intro a
            have hlt : w a < 2 ^ t := Nat.lt_of_lt_of_le (hw a) (Nat.le_trans hq_hi hpow)
            rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    _ = 0 := by rw [sumN_const, Nat.mul_zero]

/-- **Theorem 3.7 (Case 2, Exact Factorized Width Bound Including Dead 0-Sink):**
    Proves directly from the unsimplified state-space products (Pass 1 & Pass 2):
      - Pass 2: `M * (2 * M) * 3 * 4 * 2^(r - 1) + 1 = 12 * 2^r * M^2 + 1 <= 13 * 2^r * M^2`,
      - Pass 1: `(4 * M * M) * 2^(r - 1) + 1 = 2 * 2^r * M^2 + 1 <= 13 * 2^r * M^2`,
    for EVERY `r >= 2` and EVERY `M >= 1`! -/
theorem gen_width_bound (r M : Nat) (hr : r ≥ 2) (hM : M ≥ 1) :
    M * (2 * M) * 3 * 4 * 2 ^ (r - 1) + 1 ≤ 13 * 2 ^ r * (M * M) ∧
    (4 * M * M) * 2 ^ (r - 1) + 1 ≤ 13 * 2 ^ r * (M * M) := by
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have h1 : r = (r - 1) + 1 := by omega
    calc 2 ^ r = 2 ^ ((r - 1) + 1) := congrArg (2 ^ ·) h1
      _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
      _ = 2 * 2 ^ (r - 1) := Nat.mul_comm _ _
  have h2r : 2 ^ r ≥ 4 := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  have hMM : M * M ≥ 1 := Nat.mul_pos hM hM
  have hunit : 2 ^ r * (M * M) ≥ 4 := by
    calc 4 = 4 * 1 := by decide
      _ ≤ 2 ^ r * (M * M) := Nat.mul_le_mul h2r hMM
  have hp2 : M * (2 * M) * 3 * 4 * 2 ^ (r - 1) = 12 * 2 ^ r * (M * M) := by
    calc M * (2 * M) * 3 * 4 * 2 ^ (r - 1)
        = (2 * (M * M)) * 12 * 2 ^ (r - 1) := by
            rw [← Nat.mul_assoc M 2 M, Nat.mul_comm M 2, Nat.mul_assoc 2 M M, Nat.mul_assoc _ 3 4]
      _ = 12 * (2 * 2 ^ (r - 1)) * (M * M) := by
            rw [Nat.mul_right_comm (2 * (M * M)) 12 (2 ^ (r - 1)),
              Nat.mul_comm (2 * (M * M)) (2 ^ (r - 1)),
              ← Nat.mul_assoc (2 ^ (r - 1)) 2 (M * M),
              Nat.mul_comm (2 ^ (r - 1)) 2,
              Nat.mul_right_comm (2 * 2 ^ (r - 1)) (M * M) 12,
              Nat.mul_comm (2 * 2 ^ (r - 1)) 12]
      _ = 12 * 2 ^ r * (M * M) := by rw [← hpow]
  have hp1 : (4 * M * M) * 2 ^ (r - 1) = 2 * 2 ^ r * (M * M) := by
    calc (4 * M * M) * 2 ^ (r - 1)
        = (2 * 2 * (M * M)) * 2 ^ (r - 1) := by rw [Nat.mul_assoc 4 M M]
      _ = 2 * (2 * 2 ^ (r - 1)) * (M * M) := by
            rw [Nat.mul_assoc 2 2 (M * M), Nat.mul_assoc 2 (2 * (M * M)) (2 ^ (r - 1)),
              Nat.mul_right_comm 2 (M * M) (2 ^ (r - 1)), ← Nat.mul_assoc 2 (2 * 2 ^ (r - 1)) (M * M)]
      _ = 2 * 2 ^ r * (M * M) := by rw [← hpow]
  have h13 : 13 * 2 ^ r * (M * M) = 12 * 2 ^ r * (M * M) + 2 ^ r * (M * M) := by
    rw [Nat.mul_assoc 13, Nat.mul_assoc 12, ← Nat.succ_mul 12 (2 ^ r * (M * M))]
  rw [hp2, hp1, h13]
  have h2le12 : 2 * 2 ^ r * (M * M) ≤ 12 * 2 ^ r * (M * M) := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 12]
    exact Nat.mul_le_mul_right _ (by decide)
  exact ⟨by omega, by omega⟩

end HintedLattice.DualCarryBP
