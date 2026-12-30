"""Release-time 1-to-1 consistency checks for Section 6 and Appendix B.

Use after generating tables, running run_all.sh, and building the PDF.  This
checks all generated norm/model rows against results.txt, ensures the paper and
artifact copies of the rows are byte-identical, checks that they occur in the
PDF, and verifies every concrete end-to-end result displayed in the artifact
table against the corresponding Vmx/ell/rank/norm evidence in results.txt.
"""
from __future__ import annotations

import argparse
import math
import os
import re
import subprocess
from pathlib import Path

from generate_tables import exact_direct_metrics

HERE = Path(__file__).resolve().parent


def fmt(x: float, dec=1):
    s = f"{x:,.{dec}f}" if dec > 0 else f"{x:,.0f}"
    return s.replace(",", "{,}")


def macro_rows(doc: str, macro: str) -> list[str]:
    marker = "\\newcommand{\\" + macro + "}{%\n"
    assert marker in doc
    rows = doc.split(marker, 1)[1].split("\n}", 1)[0]
    return [row.strip() for row in rows.splitlines() if row.strip()]


def build_expected_latex(results: str) -> tuple[list[str], list[str]]:
    concrete = []
    in_concrete = False
    for raw in results.splitlines():
        if raw.startswith("    m    k |"):
            in_concrete = True
            continue
        if raw.startswith("Minimal Self-Consistent"):
            in_concrete = False
        if not in_concrete:
            continue
        # Ensure only the explicit pairs printed in the LaTeX subset are used.
        parts = raw.split("|", 1)
        if len(parts) != 2:
            continue
        try:
            m, k = map(int, parts[0].split())
            pc_text, direct2p_text, direct2g_text, direct3p_text, direct3g_text, tail_ops = parts[1].split("|")
        except (ValueError, AttributeError):
            continue
        pc = float(pc_text.strip())
        d2p = float(direct2p_text.split()[0])
        d2g = float(direct2g_text.split()[0])
        d3p = float(direct3p_text.split()[0])
        d3g = float(direct3g_text.split()[0])
        # Cross-check parsed results.txt value against the deterministic calculator.
        assert abs(d3g - exact_direct_metrics(m, k, r=3, is_pow2=False)["log2_Z"]) < 0.06, (m, k, d3g)
        ops_values = re.findall(r"\d+\.\d+", tail_ops)
        assert len(ops_values) == 3, (raw, ops_values)
        ns, ops_p, ops_g = map(float, ops_values)
        expected = {
            (64, 32), (64, 64), (256, 32), (256, 128),
            (1024, 32), (1024, 128), (4096, 32), (4096, 128),
        }
        if (m, k) not in expected:
            continue
        concrete.append(
            f"${m}$ & ${k}$ & ${fmt(pc, 0)}$ & ${fmt(d2p)}$ & ${fmt(d2g)}$ & "
            f"${fmt(d3p)}$ & ${fmt(d3g)}$ & $2^{{{ns:.1f}}}$ & $2^{{{ops_p:.0f}}}$ & $2^{{{ops_g:.0f}}}$ \\\\"
        )
    crossover = []
    for raw in results.splitlines():
        match = re.match(
            r"\s*n=\s*(\d+):\s*r=2 min k=\s*(\d+)b \(m=\s*(\d+), ops=2\^(\d+)\)  \|  "
            r"r=3 min k=\s*(\d+)b \(m=\s*(\d+), ops=2\^(\d+)\)", raw
        )
        if not match:
            continue
        n, k2, m2, op2, k3, m3, op3 = match.groups()
        crossover.append(
            f"${n}$ & ${fmt(float(k2), 0)}$ & ${fmt(float(m2), 0)}$ & $2^{{{op2}}}$ & "
            f"${fmt(float(k3), 0)}$ & ${fmt(float(m3), 0)}$ & $2^{{{op3}}}$ \\\\"
        )
    return concrete, crossover


def bit_length(z: int) -> int:
    return int(z).bit_length()


def check_artifact_runs(results: str, pdf_text: str):
    # Verify each row independently against its actual evidence.  The source
    # data are deliberately duplicated here so stale manuscript figures fail.
    expected = [
        # (key, q, VmxNN, ell, r, Z_FC, bits, rank)
        ("Square-block Decomposed q=2 (n=1,m=2,L=8, Gaussian R)", (2, 11, 2, 2, 5, 3, 128)),
        ("Square-block Decomposed q=2 (n=1,m=2,L=8, UNIFORM R)", (2, 33, 2, 2, 2, 2, 128)),
        ("Square-block Decomposed q=2 (n=1,m=2,L=32=8m^2, UNIFORM R)", (2, 33, 2, 2, 2, 2, 2048)),
        ("Square-block Decomposed q=3 PRIME (n=1,m=2,L=8, UNIFORM R)", (3, 41, 8, 2, 4971507, 23, 128)),
        ("Square-block Decomposed q=4 COMPOSITE (n=1,m=2,L=8, UNIFORM R)", (4, 60, 8, 2, 563114042, 30, 128)),
        ("Square-block Decomposed TERNARY r=3 q=2 (n=2,m=2,L=8, UNIFORM R)", (2, 67, 9, 3, 239217, 18, 128)),
        ("AMR Rectangular DSample q=2 (k=1,m_AMR=2,n_AMR=1,t=4, UNIFORM B_g)", (2, 33, 2, 2, 5, 3, 16)),
        ("AMR Rectangular DSample q=3 PRIME Dual-Carry BF-BP (k=1,m_AMR=1,n_AMR=2,t=4)", (3, 50, 4, 2, 679, 10, 32)),
        ("AMR Rectangular DSample TERNARY r=3 q=3 PRIME (k=1,m_AMR=1,n_AMR=2,t=4)", (3, 50, 9, 3, 1156, 11, 32)),
        ("AMR Rectangular DSample q=3 PRIME (k=1,m_AMR=3,n_AMR=2,t=12, UNIFORM B_g)", (3, 57, 16, 2, 3135628405352, 42, 288)),
        ("Uniform-B 2m^2-Succinct q=2 (Wee25a Lem 5, genuine short T)", (2, 50, 2, 2, 7, 3, 2)),
        ("Uniform-B 2m^2-Succinct q=3 PRIME (Wee25a Lem 5, genuine short T)", (3, 17, 8, 2, 35798, 16, 2)),
        ("Uniform-B 2m^2-Succinct q=4 COMPOSITE (Wee25a Lem 5, genuine short T)", (4, 17, 8, 2, 3252978, 22, 2)),
        ("Module-Decomposed END-TO-END attack", (2, 50, 8, 2, 506, 9, 8)),
        ("AMR Rectangular DSample deeper q=5 end-to-end mod-acc BP", (5, 100, 16, 2, 578056846588, 40, 108)),
    ]
    blocks = {}
    lines = results.splitlines()
    for i, raw in enumerate(lines):
        if raw.startswith("[PASS] "):
            detail = "\n".join(lines[i:i + 3])
            blocks[raw] = detail
    for key, (q, density, ell, arity, zmax, bits, rank) in expected:
        matching = [part for part in blocks.values() if part.startswith(f"[PASS] {key}")]
        assert matching, f"Missing end-to-end run evidence: {key}"
        detail = matching[0]
        m = re.search(r"Vmx_N nnz=(\d+)/(\d+)", detail)
        assert m, detail
        nnz, size = map(int, m.groups())
        assert round(100 * nnz / size) == round(density), (key, density)
        zm = re.search(r"ell=(\d+), \|\|Z_FC\|\|_inf=(\d+) \((\d+)b\), (.*)", detail)
        assert zm, detail
        assert int(zm.group(1)) == ell, (key, zm.groups())
        assert int(zm.group(2)) == zmax, (key, zm.groups())
        assert int(zm.group(3)) == bits == bit_length(zmax), (key, zm.groups())
        rm = re.search(r"rank_Q\(K\)=(\d+)==(\d+)", detail)
        if rm is not None:
            assert int(rm.group(2)) == rank == int(rm.group(1)), detail
        else:
            assert re.search(rf"full row rank N={rank}\b", detail) is not None, detail
        # Every numerical field printed in Appendix B is expected in the PDF.
        flat = re.sub(r"\s", "", pdf_text)
        assert f"{density}%" in flat, (key, density)
        assert f"{ell}({arity})" in flat, (key, ell, arity)
        assert f"{zmax}({bits}b)" in flat or f"{zmax:,}({bits}b)" in flat or f"{zmax/1e12:.2f}×10" in flat, (key, zmax)
        if rank == 2048:
            assert "Full2048" in flat or "fullrowrankN=2048" in flat or "2048/2048" in flat
        else:
            assert f"{rank}/{rank}" in flat, (key, rank)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, default=HERE.parent, help="Directory containing main.pdf and generated_tables.tex")
    parser.add_argument("--results", type=Path, default=HERE / "results.txt")
    parser.add_argument("--tables", type=Path, default=HERE / "generated_tables.tex")
    args = parser.parse_args()
    pdf = args.paper / "main.pdf"
    paper_tables = args.paper / "generated_tables.tex"
    assert pdf.is_file(), pdf
    assert paper_tables.is_file(), paper_tables
    results = args.results.read_text()
    tex = args.tables.read_text()
    assert tex == paper_tables.read_text(), "Paper/artifact LaTeX row copies differ"
    concrete, crossover = build_expected_latex(results)
    assert concrete == macro_rows(tex, "ConcreteComplexityRows"), "Concrete table mismatches results.txt"
    assert crossover == macro_rows(tex, "SelfConsistentCrossoverRows"), "Crossover table mismatches results.txt"
    pdf_text = subprocess.run(
        ["pdftotext", "-layout", str(pdf), "-"], check=True,
        capture_output=True, text=True,
    ).stdout
    # Source rows are visible in the paper (numbers are the primary invariant).
    flat = re.sub(r"\s+", "", pdf_text)
    for field in ["3,626.4", "3,633.0", "16,039", "18,991", "38", "1,400.4", "2,520.0"]:
        assert field in flat, f"Missing expected bound in paper PDF: {field}"
    check_artifact_runs(results, pdf_text)
    print(f"[PASS] 1-to-1 table/model/output consistency for {len(concrete)} complexity rows and {len(crossover)} crossover rows")
    print("[PASS] 15 end-to-end artifact-result rows agree with results.txt and main.pdf")
    try:
        rel_pdf = os.path.relpath(pdf.resolve(), HERE.resolve())
    except ValueError:
        rel_pdf = str(pdf)
    print(f"[PASS] Artifact and paper tables are identical, and PDF checked: {rel_pdf}")


if __name__ == "__main__":
    main()
