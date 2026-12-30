#!/usr/bin/env bash
set -euo pipefail

export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1

# Discover SageMath and its matching Python interpreter portably
SAGE="${SAGE:-$(command -v sage || true)}"
if [[ -z "$SAGE" ]]; then
  echo "Error: SageMath ('sage') not found in PATH. Install SageMath or set SAGE=/path/to/sage." >&2
  exit 1
fi

SAGE_DIR="$(dirname "$SAGE")"
export PATH="$SAGE_DIR:$PATH"

if [[ -n "${PY:-}" ]]; then
  PYTHON_CMD=("$PY")
elif [[ -x "$SAGE_DIR/python" ]]; then
  PYTHON_CMD=("$SAGE_DIR/python")
elif [[ -x "$SAGE_DIR/python3" ]]; then
  PYTHON_CMD=("$SAGE_DIR/python3")
else
  PYTHON_CMD=("$SAGE" -python)
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PYTHONPATH="$DIR:${PYTHONPATH:-}"
OUT="$DIR/results.txt"

{
  echo "Verification suite for: Sharp Algebraic Diagonalization Against Hinted Lattices"
  echo "Repository: https://github.com/amcrypto-jp/hinted-lattice-diagonalization"
  echo "Timestamp: $(date -u '+%Y-%m-%d %H:%M:%S UTC')"
  echo "Python: $("${PYTHON_CMD[@]}" --version)"
  echo "SageMath: $($SAGE --version)"
  echo "NumPy: $("${PYTHON_CMD[@]}" -c 'import numpy; print(numpy.__version__)')"
  echo "Host OS: $(uname -sr)"
  if command -v git >/dev/null 2>&1; then
    echo "Git: $(git --version)"
  fi
  LAKE="${LAKE:-$(PATH="$PATH:$HOME/.elan/bin:$HOME/.local/bin" command -v lake || true)}"
  if [[ -n "$LAKE" ]]; then
    echo "Lean: $("$LAKE" env lean --version | head -n 1)"
  else
    echo "Lean: not available (Check F will be skipped)"
  fi
  echo ""
  "$SAGE" "$DIR/verify_foundations.sage"
  echo ""
  if [[ "${RUN_DEEP_Q5:-0}" == "1" ]]; then
    echo "[INFO] RUN_DEEP_Q5=1: including optional full q=5 dual-carry end-to-end stress case."
  else
    echo "[INFO] Fast default: q=5 mod-acc included; optional dual-carry stress enabled via RUN_DEEP_Q5=1."
  fi
  "${PYTHON_CMD[@]}" "$DIR/verify_direct_attack.py"
  echo ""
  "${PYTHON_CMD[@]}" "$DIR/verify_bps_and_circuits.py"
  echo ""
  "${PYTHON_CMD[@]}" "$DIR/verify_extensions.py"
  echo ""
  "${PYTHON_CMD[@]}" "$DIR/generate_tables.py" --out "$DIR/generated_tables.tex"
  echo ""
  echo "========================================================================"
  echo "CHECK F: Lean 4 Machine-Checked Formal Proofs & Axiom Audit (Pure Core)"
  echo "========================================================================"
  LAKE="${LAKE:-$(PATH="$PATH:$HOME/.elan/bin:$HOME/.local/bin" command -v lake || true)}"
  if [[ -n "$LAKE" && -d "$DIR/lean" ]]; then
    (
      cd "$DIR/lean"
      "$LAKE" build
      AXIOM_OUT="$("$LAKE" env lean VerifyAxioms.lean 2>&1)"
      if echo "$AXIOM_OUT" | grep -q "sorryAx"; then
        echo "[FAIL] sorryAx detected in Lean 4 axiom audit!" >&2
        exit 1
      fi
      # Join wrapped output before parsing each axiom list and enforce the
      # custom-axiom allowlist mechanically (not just absence of sorryAx).
      while IFS= read -r axiom; do
        [[ -z "$axiom" ]] && continue
        case "$axiom" in
          propext|Classical.choice|Quot.sound) ;;
          *) echo "[FAIL] Unexpected axiom in Lean 4 audit: $axiom" >&2; exit 1 ;;
        esac
      done < <(echo "$AXIOM_OUT" | tr '\n' ' ' | grep -o '\[[^][]*\]' | tr -d '[]' | tr ',' '\n' | xargs -n1)
      THM_COUNT="$(echo "$AXIOM_OUT" | grep -c "^'HintedLattice\.")"
      if [[ "$THM_COUNT" -ne 38 ]]; then
        echo "[FAIL] Expected 38 audited universal component theorems, got $THM_COUNT" >&2
        exit 1
      fi
      echo "[PASS] Lean 4 pure-core build succeeded ($("$LAKE" env lean --version | head -n 1))"
      echo "[PASS] Axiom audit passed on $THM_COUNT universal component theorems (ZERO sorryAx; custom-axiom allowlist: propext/Classical.choice/Quot.sound)"
    )
  else
    echo "[SKIP] Lean 4 ('lake') not found in PATH; install Lean 4 (see lean/lean-toolchain) to run Check F."
  fi
} | tee "$OUT"

# Run release consistency AFTER tee has flushed and closed results.txt (no pipe-buffering race),
# using canonical resolved parent path $(cd "$DIR/.." && pwd) instead of dirname "$DIR/..".
{
  echo ""
  PAPER_DIR=""
  if [[ -f "$DIR/../generated_tables.tex" ]]; then
    if ! cmp -s "$DIR/generated_tables.tex" "$DIR/../generated_tables.tex"; then
      echo "[FAIL] Paper generated_tables.tex differs from artifact output; synchronize it before release." >&2
      exit 1
    fi
    PAPER_DIR="$(cd "$DIR/.." && pwd)"
  elif [[ -f "$DIR/paper/generated_tables.tex" ]]; then
    if ! cmp -s "$DIR/generated_tables.tex" "$DIR/paper/generated_tables.tex"; then
      echo "[FAIL] Standalone paper/generated_tables.tex differs from artifact output." >&2
      exit 1
    fi
    PAPER_DIR="$DIR/paper"
  fi
  if [[ -n "$PAPER_DIR" && -f "$PAPER_DIR/main.pdf" ]]; then
    "${PYTHON_CMD[@]}" "$DIR/verify_release_consistency.py" --paper "$PAPER_DIR"
  else
    echo "[SKIP] No PDF in the current publication layout; generated-table/result consistency checks only."
  fi
  echo ""
  echo "ALL ARTIFACT CHECKS PASSED."
  echo "Tip: python3 demo_toy_attack.py runs a short walkthrough on one instance."
} | tee -a "$OUT"
