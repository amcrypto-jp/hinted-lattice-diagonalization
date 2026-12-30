/-
  VerifyAxioms.lean

  Axiom audit for the 38 universal component theorems in the HintedLattice
  Lean 4 formalization. Running `lake env lean VerifyAxioms.lean` prints the
  exact axiom set of each theorem; none may contain `sorryAx` or any custom
  axiom.
-/

import HintedLattice

-- Lemma 2.2 & Theorem 4.4 Part 1 (Gadget kernel S, closed-form O(k) integer inverse, single-block LWE recovery)
#print axioms HintedLattice.GadgetKernel.gadget_kernel_mod_q
#print axioms HintedLattice.GadgetKernel.S1_col_l1_le
#print axioms HintedLattice.GadgetKernel.recoverE0Num_mulS1
#print axioms HintedLattice.GadgetKernel.mulS1_injective
#print axioms HintedLattice.GadgetKernel.direct_lwe_secret_recovery

-- Theorem 3.7 (Barrington-free carry-propagating layered BPs: pow2 & arbitrary q >= 2, end-to-end Pass 1 -> Pass 2)
#print axioms HintedLattice.DualCarryBP.pow2Carry_le
#print axioms HintedLattice.DualCarryBP.pow2_output_exact
#print axioms HintedLattice.DualCarryBP.pow2_width_bound
#print axioms HintedLattice.DualCarryBP.pass1_guarantees
#print axioms HintedLattice.DualCarryBP.pass2_carry_bounds
#print axioms HintedLattice.DualCarryBP.pass2_exact_mod_q
#print axioms HintedLattice.DualCarryBP.pass1_pass2_exact_mod_q
#print axioms HintedLattice.DualCarryBP.pass2_high_bitSlices_vanish
#print axioms HintedLattice.DualCarryBP.gen_width_bound

-- Lemma 3.3, Theorem 3.4 Part 1, Theorem 3.6, Theorem 4.1, Theorem 4.4 Part 1
-- (J row sparsity & identity, R-independent recursive doubling 1 + d*kappa_q, diagonalization, rank-K kernel, full multi-block LWE)
#print axioms HintedLattice.MatrixCommitment.weeJ_row_l1_le
#print axioms HintedLattice.MatrixCommitment.weeJ_gadget_identity
#print axioms HintedLattice.MatrixCommitment.wee_base_identity_mod_q
#print axioms HintedLattice.MatrixCommitment.wee_doubling_step_R_independent
#print axioms HintedLattice.MatrixCommitment.wee_recursive_doubling_R_independent
#print axioms HintedLattice.MatrixCommitment.diagonalization_cancellation
#print axioms HintedLattice.MatrixCommitment.kernel_K_valid_full_rank_norm
#print axioms HintedLattice.MatrixCommitment.direct_lwe_multi_block_recovery

-- Theorem 4.3 (Pass-through Delta-compression exact two-case interval bound & width contraction)
#print axioms HintedLattice.DeltaCompression.interval_length_step
#print axioms HintedLattice.DeltaCompression.interval_invariant
#print axioms HintedLattice.DeltaCompression.touched_chunks_le
#print axioms HintedLattice.DeltaCompression.width_contraction

-- Theorem 3.8 & Remark 3.9 (Closed-form recurrence, Eq. (15), global r = 3 optimality & direct-M' optimality)
#print axioms HintedLattice.NormRecurrence.norm_recurrence_unroll
#print axioms HintedLattice.NormRecurrence.closed_form_trapdoor_bound
#print axioms HintedLattice.NormRecurrence.arity3_unique_global_min
#print axioms HintedLattice.NormRecurrence.arity3_unique_global_min_universal
#print axioms HintedLattice.NormRecurrence.arity3_direct_Mprime_min

-- Theorem 5.8 (Native Module-Decomposed SIS negacyclic phi-embedding, d*kappa_q step & L-level induction)
#print axioms HintedLattice.ModuleEmbedding.phiMat_add
#print axioms HintedLattice.ModuleEmbedding.phiMat_mul
#print axioms HintedLattice.ModuleEmbedding.phiMat_col0
#print axioms HintedLattice.ModuleEmbedding.phiMat_infNorm
#print axioms HintedLattice.ModuleEmbedding.binary_poly_mul_bound
#print axioms HintedLattice.ModuleEmbedding.module_doubling_step_bound
#print axioms HintedLattice.ModuleEmbedding.module_recursive_doubling_bound
