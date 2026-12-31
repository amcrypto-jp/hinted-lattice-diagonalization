# Verification artifact for *Sharp Algebraic Diagonalization Against Hinted Lattices*

Companion to the paper by Mounir IDRASSI (AM Crypto, Japan, 2026), MIT licensed.
Integrity hashes for all sources and reference outputs are in `SHA256SUMS`.

- `paper/short/main.pdf` — concise 12-page self-contained technical note.
- `paper/main.pdf` — extended 39-page technical report (whose theorem numbering is used in the verification table, scripts, and Lean modules below).

## Quickstart

```bash
sha256sum -c SHA256SUMS     # authenticate the frozen release files first
./run_all.sh                # runs Checks A-F, writes results.txt (~1 minute)
```

For a short, readable demonstration of the attack on one instance (plain Python + NumPy; no SageMath required; if NumPy is installed only in your Sage environment, run it with that Python interpreter):

```bash
python3 demo_toy_attack.py
```

The demo builds a decomposed SIS instance (*n* = 1, *m* = 2, *q* = 3), recovers
the gadget trapdoor and a full-rank kernel (certifying `rank_Q(K) = 128`), runs
noiseless LWE recovery on the *q* = 3 toy trapdoor, and walks through the
paper's composite-modulus Example 4.5 (*q* = 15 with nonzero projected error).

## What is verified

The paper proves the following statements. Each has a corresponding script or
Lean module, listed below.

| Paper result | Content | Verified by |
| --- | --- | --- |
| Lemma 2.2 | Gadget kernel **S** (rank, determinant, column norms) | `verify_foundations.sage` (A) |
| Lemma 3.3 | Row sparsity of Wee's matrix **J**<sub>*L*<sub>base</sub></sub> (≤ 1 at *q* = 2<sup>*k*</sup>, else ≤ *k*) | A; `MatrixCommitment.lean` |
| Theorem 3.4 | Matrix commitment lemma over ℤ (decomposed and succinct) | A, B; `MatrixCommitment.lean` |
| Theorem 3.6 | Direct column-wise bilinear diagonalization | B (`verify_direct_attack.py`) |
| Theorem 3.7 | Carry-propagating layered branching programs (both modulus cases) | C (`verify_bps_and_circuits.py`); `DualCarryBP.lean` |
| Theorem 3.8 | Explicit norm bound and optimal arity *r* = 3 | E (`generate_tables.py`); `NormRecurrence.lean` |
| Remark 3.9 | Uncached direct-**M'** variant | B; `NormRecurrence.lean` |
| Theorem 4.1 | Independence of **R** and σ | A, B; `MatrixCommitment.lean` |
| Theorem 4.3 | Sub-quadratic block thresholds (base-*b* digits, Δ-compression) | D (`verify_extensions.py`); `DeltaCompression.lean` |
| Theorem 4.4 | Closed-form integer LWE recovery for every *q* ≥ 2 | A; `GadgetKernel.lean`, `MatrixCommitment.lean` |
| Theorem 5.1 | Uniform-**B** succinct SIS and LWE | B |
| Theorem 5.2 | AMR rectangular `DSample` at *t* = 2*mn* and `ExtDSIS` | B |
| Theorem 5.7 | *L* = 1 equivalence with plain SIS/LWE | A |
| Theorem 5.8 | Module/ring variants (negacyclic embedding) | D; `ModuleEmbedding.lean` |
| Proposition C.1 | Parallel-comparison NC<sup>1</sup> circuit without general division | C |

Checks are labeled A-F in `run_all.sh`:

- **A** — `verify_foundations.sage`: gadgets, kernels, closed-form LWE recovery, and the *L* = 1 equivalence.
- **B** — `verify_direct_attack.py`: end-to-end diagonalization over ℤ, including binary and ternary merging and the uncached variant.
- **C** — `verify_bps_and_circuits.py`: branching programs and the comparison NC<sup>1</sup> circuit, at moduli up to 81 bits.
- **D** — `verify_extensions.py`: base-*b* compression, narrow succinct hints, and the module embedding.
- **E** — `generate_tables.py`: the explicit norm bounds and the rows of the paper's complexity table.
- **F** — `lean/`: six Lean 4 modules and `VerifyAxioms.lean`, checked by `lake env lean VerifyAxioms.lean`.

## Scope

All openings and kernels are held in Python arbitrary-precision integers (or
Sage `ZZ`) and are never reduced modulo *q*. The Lean proofs are universally
quantified and contain no `sorry`; they use only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

Checks A-E run the attack end to end at small parameters (*n* ∈ {1, 2},
*m* ∈ {1, 2, 3}, *q* ∈ {2, 3, 4, 5}) in all four families. They are consistency
checks, not asymptotic evidence. Check F proves 38 component theorems, not an
end-to-end implementation. The probabilistic reductions (Corollaries 5.5 and
5.6 and Theorem 5.7) are pen-and-paper proofs and are covered by neither check.

## Repository layout

| Path | Role |
| --- | --- |
| `run_all.sh` | Runs Checks A-F and writes `results.txt` |
| `demo_toy_attack.py` | Readable walkthrough on one instance |
| `core_lattice.py` | Gadgets, kernel **S**, and the commitment engines |
| `verify_foundations.sage` | Check A |
| `verify_direct_attack.py` | Check B |
| `verify_bps_and_circuits.py` | Check C |
| `verify_extensions.py` | Check D |
| `generate_tables.py` | Check E and the generated LaTeX rows |
| `verify_release_consistency.py` | Cross-checks table rows and the paper PDF |
| `lean/` | Check F (six modules, `VerifyAxioms.lean`) |
| `results.txt` | Captured transcript of the reference run |
| `SHA256SUMS` | Checksums for the release files |
| `RELEASE.md` | Verified environment and reproduction notes |
| `LICENSE` | MIT license |

## Reproducing the checks

`run_all.sh` requires SageMath (with NumPy) on `PATH`, or a `SAGE` variable
pointing to a Sage executable. Lean 4 (via `lake`, matching
`lean/lean-toolchain`) is needed only for Check F.

```bash
./run_all.sh                       # default suite
RUN_DEEP_Q5=1 ./run_all.sh         # additionally the full q=5 dual-carry case
python verify_release_consistency.py --paper paper/   # PDF/table cross-check
cd lean && lake build && lake env lean VerifyAxioms.lean   # Lean only
```

`./run_all.sh` overwrites `results.txt` with the local timestamp and timings,
so authenticate the release files with `sha256sum -c SHA256SUMS` *before*
running it. The optional `RUN_DEEP_Q5=1` run keeps full dual-carry tables and
is slower and more memory-hungry; the default run already includes the fast
*q* = 5 accumulator case.
