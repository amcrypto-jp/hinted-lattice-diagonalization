# Release notes

## Publication

- **Repository:** https://github.com/amcrypto-jp/hinted-lattice-diagonalization
- **Contents:** paper sources in `paper/`, the SageMath/Python verification
  suite, and Lean 4 component proofs in `lean/`.

## Verified environment (captured locally, 2026-12-30 UTC)

- Python **3.12.16**
- SageMath **10.10**
- NumPy **2.5.5**
- Lean **4.37.1** (`x86_64-unknown-linux-gnu`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, release)
- Host OS: **Linux 7.0.0-56-generic**
- Git **2.53.0**
- pdfTeX **3.141592653-2.6-1.40.28 (TeX Live 2025/Debian)**
- latexmk **4.87**

## Verification record

The bundled `results.txt` records all checks passing (A-F plus the release
consistency check), the environment versions above, the generated model rows,
and the Lean axiom audit:

- **Checks A-E** — the exact over-ℤ suite: gadget and kernel arithmetic,
  closed-form LWE recovery including the *T* = 0 boundary at *q* ∈ {2, 3} (no
  false positives in 200 trials), the *L* = 1 equivalence, end-to-end
  diagonalization at binary and ternary merging arities, the uncached variant
  of Remark 3.9 (which lowers `||Z_{F,C}||_inf` from 239,217 to 87,501 on the
  same *q* = 2 instance), the non-dyadic radix case (*q*, *b*) = (32, 6) with
  κ<sub>*q*,*b*</sub> = 2, the *N* < *m*<sub>com</sub> padding boundary, a
  large-modulus regression at *q* = 8589934583, zero-**W** and zero-**R**
  boundary cases, stored-layer carry invariants with width ≤ 13 · 2<sup>*r*</sup> *M*<sup>2</sup>,
  and the deeper AMR case at *q* = 5 (rank 108/108).
- **Check F** — **38 universally quantified Lean component theorems** in six
  modules: closed-form gadget-kernel inversion and multi-block LWE recovery,
  end-to-end Pass 1 → Pass 2 dual-carry extraction, *d*-level **R**-independent
  doubling, the closed-form Eq. (15) recurrence, the arity optimality results,
  and *L*-level module doubling. The audit enforces the axiom allowlist
  `{propext, Classical.choice, Quot.sound}` and rejects `sorryAx` and ground
  checks.
- **Consistency** — **8** concrete complexity rows and **4** crossover rows
  matching `results.txt` and `paper/main.pdf`, and **15** end-to-end runs
  independently rechecked by `verify_release_consistency.py`.
- **Resources** — full suite runs in about a minute on the reference machine,
  with peak RSS below 500 MiB. The optional full *q* = 5 dual-carry case is
  enabled by `RUN_DEEP_Q5=1 ./run_all.sh` and is not required for the default
  regression.

## Reproduction

From a clean checkout, authenticate the release files **before** running
`run_all.sh` (it rewrites `results.txt` with fresh timestamps):

```bash
sha256sum -c SHA256SUMS
./run_all.sh
```

For a readable demonstration of the attack on one instance (plain Python + NumPy; use the Sage Python interpreter if NumPy is installed only there):

```bash
python3 demo_toy_attack.py
```

For only the Lean build and axiom audit:

```bash
cd lean && lake build && lake env lean VerifyAxioms.lean
```

For only the paper/artifact consistency check:

```bash
python verify_release_consistency.py --paper paper/
```

For an independent rebuild of the paper:

```bash
cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Scope

The Lean modules prove 38 component theorems, not an end-to-end
implementation of the attack. The concrete complexity figures are sufficient
upper-bound models, not minimum attack requirements. Checks A-E are
small-parameter consistency checks. The probabilistic reductions are ordinary
pen-and-paper proofs, and the small exact succinct instances validate
algebraic relations rather than the full conditional-Gaussian hint
distribution.

## Integrity hashes (this revision)

Artifact source and reference output hashes are listed in `SHA256SUMS` (25 files).
The compiled PDF `paper/main.pdf` (39 pages) has SHA-256:

```text
58a82640f0e6a5369fce841eab2df2b65445072139c686e8a915e4c0147c7d8d  paper/main.pdf
```
