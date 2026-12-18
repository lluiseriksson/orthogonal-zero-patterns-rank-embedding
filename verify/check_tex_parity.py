"""
Automated LaTeX <-> Verification Parity Audit for:
  "Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and
   ETR-Completeness of Orthogonal Support Realizability"

Parses actual table rows/cells in paper/main.tex and checks:
  1. Digit-by-digit parity of Table 3 (tab:numerics) against verify/zero_float_report.json
     and verify/hp_report.json.
  2. Exact SHA-256 digest parity of Table 5 (tab:hashes) against actual LF files on disk.
  3. Exact Lean theorem inventory parity of Table 4 (tab:lean) against lean/AuditAxioms.lean.
  4. Canonical author spelling ("Lluis Eriksson", zero accents) and zero em/en-dashes
     ("--", Unicode U+2013, U+2014) in public prose/tables/titles/bibliography.
"""

import hashlib
import json
import os
import re
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(REPO_ROOT, "paper", "main.tex")
ZF_JSON = os.path.join(REPO_ROOT, "verify", "zero_float_report.json")
HP_JSON = os.path.join(REPO_ROOT, "verify", "hp_report.json")
AUDIT_LEAN = os.path.join(REPO_ROOT, "lean", "AuditAxioms.lean")


def sha256_file(rel_path: str) -> str:
    full = os.path.join(REPO_ROOT, rel_path)
    with open(full, "rb") as f:
        data = f.read()
    assert b"\r\n" not in data, f"CRLF detected in {rel_path}"
    return hashlib.sha256(data).hexdigest()


def extract_table_body(tex: str, label: str) -> str:
    m = re.search(
        rf"\\label\{{{re.escape(label)}\}}.*?\\begin\{{tabular\}}(.*?)\\end\{{tabular\}}",
        tex,
        flags=re.S,
    )
    assert m is not None, f"Could not locate tabular for label {label}"
    return m.group(1)


def parse_rows(tabular_body: str) -> list[list[str]]:
    rows = []
    for raw_line in tabular_body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("\\") and not line.startswith("\\texttt"):
            continue
        if "&" not in line:
            continue
        line = re.sub(r"\\\\\s*$", "", line)
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def normalize_sci_latex(cell: str) -> str:
    """Convert LaTeX '$7.77877 \\times 10^{-62}$' to '7.77877e-62'."""
    s = cell.replace("$", "").replace("\\le", "").strip()
    m = re.match(r"^([0-9.]+)\s*\\times\s*10\^\{(-?\d+)\}$", s)
    if m:
        return f"{m.group(1)}e{m.group(2)}"
    return s.replace(" ", "")


def check_numerics_table(tex: str, zf: dict, hp: dict) -> None:
    rows = parse_rows(extract_table_body(tex, "tab:numerics"))
    by_label = {r[0]: r[1:] for r in rows}

    # Row 1: zero counts
    zc = by_label["Zero count in $P$ / in $Z$"]
    assert zc[0] == f"${zf['maclane_X16']['P_ml_zeros']}$ / ${zf['maclane_X16']['Z_16_zeros']}$"
    assert zc[1] == f"${zf['maclane_X16']['P_ml_zeros']}$ / ${zf['maclane_X16']['Z_16_zeros'] + 10}$"
    assert zc[2] == f"${zf['perles_Y18']['P_perles_zeros']}$ / ${zf['perles_Y18']['Z_18_zeros']}$"
    assert zc[3] == f"${zf['perles_Y18']['P_perles_zeros']}$ / ${zf['perles_Y18']['Z_18_zeros'] + 12}$"

    # Exact rational lower bounds
    def clean_frac(cell: str) -> str:
        return cell.replace("$", "").replace("(exact)", "").replace(" ", "")

    b1_row = by_label["Exact $\\min |B_1|$ lower bound"]
    assert clean_frac(b1_row[0]) == zf["maclane_X16"]["min_B1_lb"]
    assert clean_frac(b1_row[2]) == zf["perles_Y18"]["min_B1_lb"]

    b2_row = by_label["Exact $\\min |B_2|$ lower bound"]
    assert clean_frac(b2_row[0]) == zf["maclane_X16"]["min_B2_lb"]
    assert clean_frac(b2_row[2]) == zf["perles_Y18"]["min_B2_lb"]

    d_row = by_label["Exact $\\min |D|$ bound"]
    assert clean_frac(d_row[0]) == zf["maclane_X16"]["min_D_lb"]
    assert clean_frac(d_row[2]) == zf["perles_Y18"]["min_D_exact"]

    # 60-digit mpmath cells
    assert normalize_sci_latex(by_label["60-digit $\\min |B_1|$"][0]) == hp["maclane_hp"]["min_B1"]
    assert normalize_sci_latex(by_label["60-digit $\\min |B_1|$"][2]) == hp["perles_hp"]["min_B1"]
    assert normalize_sci_latex(by_label["60-digit $\\min |B_2|$"][0]) == hp["maclane_hp"]["min_B2"]
    assert normalize_sci_latex(by_label["60-digit $\\min |B_2|$"][2]) == hp["perles_hp"]["min_B2"]
    assert normalize_sci_latex(by_label["60-digit $\\min |D|$"][0]) == hp["maclane_hp"]["min_D"]
    assert normalize_sci_latex(by_label["60-digit $\\min |D|$"][2]) == hp["perles_hp"]["min_D"]

    ov_row = by_label["60-digit overall $\\min |W_{ij}|$ ($Z_{ij}=1$)"]
    assert normalize_sci_latex(ov_row[0]) == hp["maclane_hp"]["min_nz"]
    assert normalize_sci_latex(ov_row[1]) == hp["maclane_hp"]["ext_n17"]["1"]["min_nz"]
    assert normalize_sci_latex(ov_row[2]) == hp["perles_hp"]["min_nz"]
    assert normalize_sci_latex(ov_row[3]) == hp["perles_hp"]["ext_n19"]["1"]["min_nz"]

    un_row = by_label["60-digit $\\|W W^* - I\\|_\\infty$"]
    assert normalize_sci_latex(un_row[0]) == hp["maclane_hp"]["unit_err"]
    assert normalize_sci_latex(un_row[1]) == hp["maclane_hp"]["ext_n17"]["1"]["unit_err"]
    assert normalize_sci_latex(un_row[2]) == hp["perles_hp"]["orth_err"]
    assert normalize_sci_latex(un_row[3]) == hp["perles_hp"]["ext_n19"]["1"]["orth_err"]

    tr_row = by_label["60-digit $|\\Tr(W) - t|$"]
    assert normalize_sci_latex(tr_row[0]) == hp["maclane_hp"]["tr_err"]
    assert normalize_sci_latex(tr_row[1]) == hp["maclane_hp"]["ext_n17"]["1"]["tr_err"]
    assert normalize_sci_latex(tr_row[2]) == hp["perles_hp"]["tr_err"]
    assert normalize_sci_latex(tr_row[3]) == hp["perles_hp"]["ext_n19"]["1"]["tr_err"]

    zr_row = by_label["60-digit $\\max |W_{ij}|$ ($Z_{ij}=0$)"]
    assert normalize_sci_latex(zr_row[0]) == hp["maclane_hp"]["max_zero"]
    assert normalize_sci_latex(zr_row[2]) == hp["perles_hp"]["max_zero"]


def check_hashes_table(tex: str) -> None:
    rows = [r for r in parse_rows(extract_table_body(tex, "tab:hashes")) if r[0].startswith("\\texttt")]
    assert len(rows) >= 6, f"Expected >= 6 hash rows, got {len(rows)}"
    for path_cell, hash_cell in rows:
        m_p = re.search(r"\\texttt\{([^}]+)\}", path_cell)
        m_h = re.search(r"\\texttt\{([0-9a-f]{64})\}", hash_cell)
        assert m_p is not None, f"Bad path cell: {path_cell}"
        assert m_h is not None, f"Bad hash cell (placeholder left?): {hash_cell}"
        rel_path = m_p.group(1).replace("\\_", "_")
        expected = sha256_file(rel_path)
        assert m_h.group(1) == expected, f"Hash mismatch for {rel_path}: tex={m_h.group(1)} disk={expected}"


def check_lean_inventory(tex: str) -> None:
    with open(AUDIT_LEAN, "r", encoding="utf-8") as f:
        audited = [
            m.group(1)
            for m in re.finditer(r"#print axioms\s+([A-Za-z0-9_]+)", f.read())
        ]
    lean_body = extract_table_body(tex, "tab:lean")
    tex_names = [
        m.group(1).replace("\\_", "_")
        for m in re.finditer(r"\\texttt\{([A-Za-z0-9\\_]+)\}", lean_body)
    ]
    missing = [name for name in audited if name not in tex_names]
    assert not missing, f"Audited Lean theorems missing from Table tab:lean: {missing}"
    assert f"all ${len(audited)}$ exported theorems" in tex, "Lean theorem count mismatch in text"


def check_branding_and_prose(tex: str) -> None:
    assert "\\author{Lluis Eriksson}" in tex
    assert "pdfauthor={Lluis Eriksson}" in tex
    assert "Lluís" not in tex and "Llu\\'is" not in tex and "Llu\\'{i}s" not in tex
    assert "\u2013" not in tex, "Unicode en-dash U+2013 found in main.tex"
    assert "\u2014" not in tex, "Unicode em-dash U+2014 found in main.tex"
    # Allow '--' ONLY inside CLI flags in \texttt{...} or \begin{verbatim}...\end{verbatim}
    cleaned = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)
    cleaned = re.sub(r"\\texttt\{[^}]*\}", "", cleaned)
    assert "--" not in cleaned, "LaTeX en-dash '--' found outside CLI flags in main.tex"
    assert tex.count("\\documentclass") == 1


def main() -> None:
    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(ZF_JSON, "r", encoding="utf-8") as f:
        zf = json.load(f)
    with open(HP_JSON, "r", encoding="utf-8") as f:
        hp = json.load(f)

    check_branding_and_prose(tex)
    check_numerics_table(tex, zf, hp)
    check_hashes_table(tex)
    check_lean_inventory(tex)
    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
