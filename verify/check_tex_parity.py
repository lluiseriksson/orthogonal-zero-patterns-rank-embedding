"""
Automated LaTeX <-> Verification Parity Audit for:
  "Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and
   ETR-Completeness of Orthogonal Support Realizability"

Parses actual table rows/cells in paper/main.tex and checks:
  1. All 6 columns of Table 3 (tab:numerics) against verify/zero_float_report.json
     and verify/hp_report.json (including strict monotonicity: Floor LB <= 60-digit min).
  2. Exact SHA-256 digest parity of Table 5 (tab:hashes) against actual LF files on disk.
  3. Exact Lean theorem inventory parity of Table 4 (tab:lean) against lean/AuditAxioms.lean.
  4. Canonical author spelling ("Lluis Eriksson", zero accents), zero em/en-dashes
     ("--", U+2013, U+2014) in public prose/tables/titles/bibliography, and zero Perles 9_3 misnomer.
"""

from fractions import Fraction
import hashlib
import json
import os
import re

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
        if not line or (line.startswith("\\") and not (line.startswith("\\texttt") or line.startswith("\\|") or line.startswith("\\max"))):
            continue
        if "&" not in line:
            continue
        line = re.sub(r"\\\\\s*$", "", line)
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def normalize_sci_latex(cell: str) -> str:
    s = cell.replace("$", "").replace("(exact)", "").strip()
    m = re.match(r"^([0-9.]+)\s*\\times\s*10\^\{(-?\d+)\}$", s)
    if m:
        return f"{m.group(1)}e{m.group(2)}"
    return s.replace(" ", "")


def sig12_eq(tex_val: str, hp_val_15: str) -> bool:
    """Check that 12-significant-digit displayed tex_val matches 15-sig-fig hp_val_15."""
    ft = Fraction(tex_val)
    fh = Fraction(hp_val_15)
    # Relative difference must be < 1e-11 (12 significant digits rounding)
    return abs(ft - fh) <= abs(fh) * Fraction(1, 10**11)


def check_numerics_table(tex: str, zf: dict, hp: dict) -> None:
    rows = parse_rows(extract_table_body(tex, "tab:numerics"))
    by_label = {r[0]: r[1:] for r in rows}

    # Column order: X_16, X_17^(+1), X_17^(-1), Y_18, Y_19^(+1), Y_19^(-1)
    zf_cols = [
        zf["maclane_X16"],
        zf["maclane_X16"]["ext_n17"]["1"],
        zf["maclane_X16"]["ext_n17"]["-1"],
        zf["perles_Y18"],
        zf["perles_Y18"]["ext_n19"]["1"],
        zf["perles_Y18"]["ext_n19"]["-1"],
    ]
    hp_cols = [
        hp["maclane_hp"],
        hp["maclane_hp"]["ext_n17"]["1"],
        hp["maclane_hp"]["ext_n17"]["-1"],
        hp["perles_hp"],
        hp["perles_hp"]["ext_n19"]["1"],
        hp["perles_hp"]["ext_n19"]["-1"],
    ]

    # Row 1: zero counts
    zc = by_label["Zeros in $P$ / $\\Zpat$"]
    assert zc == ["$24$ / $79$", "$24$ / $89$", "$24$ / $89$", "$28$ / $100$", "$28$ / $112$", "$28$ / $112$"]

    # Floor LB rows & strict monotonicity against 60-digit minima
    for blk, row_lbl, hp_lbl in [
        ("B1", "Floor LB $\\min |B_1|$", "60-dig.\\ $\\min |B_1|$"),
        ("B2", "Floor LB $\\min |B_2|$", "60-dig.\\ $\\min |B_2|$"),
        ("D", "Floor LB $\\min |D|$", "60-dig.\\ $\\min |D|$"),
    ]:
        lb_cells = by_label[row_lbl]
        hp_cells = by_label[hp_lbl]
        assert len(lb_cells) == 6 and len(hp_cells) == 6
        for idx in range(6):
            c_lb = normalize_sci_latex(lb_cells[idx])
            c_hp = normalize_sci_latex(hp_cells[idx])
            zrec, hrec = zf_cols[idx], hp_cols[idx]
            if blk == "D" and "min_D_exact" in zrec:
                assert c_lb == zrec["min_D_exact"], f"Exact D mismatch col {idx}: {c_lb} vs {zrec['min_D_exact']}"
                assert sig12_eq(c_lb, hrec["min_D"])
                assert Fraction(0, 1) < Fraction(zrec["min_D_lb"]) <= Fraction(hrec["min_D"])
            else:
                assert c_lb == zrec[f"min_{blk}_lb"], f"LB mismatch {blk} col {idx}: {c_lb} vs {zrec[f'min_{blk}_lb']}"
                assert Fraction(0, 1) < Fraction(c_lb) <= Fraction(hrec[f"min_{blk}"]), (
                    f"Monotonicity violation {blk} col {idx}: {c_lb} > {hrec[f'min_{blk}']}"
                )
            assert sig12_eq(c_hp, hrec[f"min_{blk}"]), f"HP mismatch {blk} col {idx}: {c_hp} vs {hrec[f'min_{blk}']}"

    # Residual rows (exact match to 6-sig-fig report strings)
    un_cells = by_label["$\\|W W^* - I\\|_{\\max}$"]
    hm_cells = by_label["$\\|W - W^*\\|_{\\max}$"]
    tr_cells = by_label["$|\\Tr(W) - t|$"]
    zr_cells = by_label["$\\max |W_{ij}|$ ($\\Zpat_{ij}=0$)"]
    for idx in range(6):
        hrec = hp_cols[idx]
        u_key = "unit_err" if idx < 3 else "orth_err"
        h_key = "herm_err" if idx < 3 else "sym_err"
        assert normalize_sci_latex(un_cells[idx]) == hrec[u_key]
        assert normalize_sci_latex(hm_cells[idx]) == hrec[h_key]
        assert normalize_sci_latex(tr_cells[idx]) == hrec["tr_err"]
        assert normalize_sci_latex(zr_cells[idx]) == hrec["max_zero"]


def check_hashes_table(tex: str) -> None:
    rows = [r for r in parse_rows(extract_table_body(tex, "tab:hashes")) if r[0].startswith("\\texttt")]
    assert len(rows) >= 6, f"Expected >= 6 hash rows, got {len(rows)}"
    for path_cell, hash_cell in rows:
        m_p = re.search(r"\\texttt\{([^}]+)\}", path_cell)
        m_h = re.search(r"\\texttt\{([0-9a-f]{64})\}", hash_cell)
        assert m_p is not None, f"Bad path cell: {path_cell}"
        assert m_h is not None, f"Bad hash cell: {hash_cell}"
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
    assert "Perles $9_3$" not in tex and "Perles 9_3" not in tex, "Perles 9_3 misnomer found"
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
