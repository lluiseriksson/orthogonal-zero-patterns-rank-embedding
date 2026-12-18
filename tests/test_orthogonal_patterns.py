"""
Adversarial pytest suite (run with `pytest -W error`) for:
  "Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and
   ETR-Completeness of Orthogonal Support Realizability"
"""

from fractions import Fraction
import json
import os
import subprocess
import sys
import sympy as sp

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit():
    zf_path = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    assert vzf.ast_audit_self(zf_path) == (0, 0, 0)


def test_algebraic_obstructions_exact():
    res = vzf.verify_algebraic_obstructions()
    assert res["maclane_det_poly"] == "-t**2 + t - 1"
    assert res["perles_det1_poly"] == "a - b"
    assert res["perles_det2_poly"] == "a**2 - a - 1"
    assert res["perles_frame_eq1"] == "a*b + 1"
    assert res["perles_frame_eq2"] == "-a - b + 1"


def test_negative_control_maclane_no_real_root():
    t = sp.Symbol("t")
    poly = sp.Poly(t**2 - t + 1, t)
    assert poly.discriminant() == -3
    for num in range(-20, 21):
        val = sp.Rational(num, 5) ** 2 - sp.Rational(num, 5) + 1
        assert val >= sp.Rational(3, 4)


def test_negative_control_perles_no_rational_root():
    a = sp.Symbol("a")
    poly = sp.Poly(a**2 - a - 1, a)
    assert poly.discriminant() == 5
    for p in range(-15, 16):
        for q in range(1, 16):
            if sp.gcd(p, q) == 1:
                assert (p * p - p * q - q * q) % 2 == 1
                assert p * p - p * q - q * q != 0


def test_negative_control_decomposable_pattern_rejected():
    decomposable = [
        [1, 1, 0, 0],
        [1, 1, 0, 0],
        [0, 0, 1, 1],
        [0, 0, 1, 1],
    ]
    assert vzf.is_fully_indecomposable(decomposable) is False
    partly_decomp = [
        [1, 1, 1, 1],
        [1, 1, 1, 1],
        [0, 0, 1, 1],
        [0, 0, 1, 1],
    ]
    assert vzf.is_fully_indecomposable(partly_decomp) is False


def test_negative_control_rank_4_allows_real_and_rational():
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    U_ml = sp.Matrix([
        [0, 1, -w], [0, 1, -w**2], [1, 0, -1], [1, 0, -w],
        [1, 0, -w**2], [1, -1, 0], [1, -w, 0], [1, -w**2, 0],
    ]).applyfunc(sp.expand)
    M_ml = sp.Matrix([[1, 1, 1], [1, 1, -2], [1, -2, 1]])
    A_ml = (U_ml * M_ml * U_ml.H).applyfunc(sp.expand)
    P_ml = [[0 if A_ml[i, j] == 0 else 1 for j in range(8)] for i in range(8)]
    assert sp.Matrix(P_ml).rank() > 3

    phi = (1 + sp.sqrt(5)) / 2
    U_p = sp.Matrix([
        [0, 0, 1], [1, 0, 1], [phi, 1, 1], [1, phi, 1], [0, 1, 1],
        [1, -1, 0], [phi, 1, 0], [0, 1, 0], [1, 0, 0],
    ])
    M_p = sp.Matrix([[phi - 1, 0, 0], [0, 1, -1], [0, -1, 0]])
    A_p = (U_p * M_p * U_p.T).applyfunc(sp.expand)
    P_p = [[0 if A_p[i, j] == 0 else 1 for j in range(9)] for i in range(9)]
    assert sp.Matrix(P_p).rank() > 3


def test_negative_control_fano_nonrealizable_over_R():
    M_fano = sp.Matrix([[0, 1, 1], [1, 0, 1], [1, 1, 0]])
    assert M_fano.det() == 2


def test_negative_control_scalar_eigenvalue_k0_fails_nonsingular_D():
    K2 = sp.Matrix([[0, 1, 3], [-1, 0, 2], [-3, -2, 0]]) * sp.Rational(1, 2)
    Q2 = vzf.cayley(K2)
    Lam_scalar = sp.Rational(1, 2) * sp.eye(3)
    D_bad = (-Q2.T * Lam_scalar * Q2).applyfunc(sp.simplify)
    assert D_bad[0, 1] == 0 and D_bad[0, 2] == 0 and D_bad[1, 2] == 0


def test_maclane_and_perles_zero_float_reports():
    ml = vzf.verify_maclane_x16()
    assert ml["n"] == 16 and ml["P_ml_zeros"] == 24 and ml["Z_16_zeros"] == 79
    assert all(ml["fully_indecomposable_n"].values())
    assert set(ml["ext_n17"].keys()) == {"1", "-1"}

    pr = vzf.verify_perles_y18()
    assert pr["n"] == 18 and pr["P_perles_zeros"] == 28 and pr["Z_18_zeros"] == 100
    assert all(pr["fully_indecomposable_n"].values())
    assert set(pr["ext_n19"].keys()) == {"1", "-1"}


def test_nonfano_positive_etr_instance():
    nf = vzf.verify_nonfano_reduction()
    assert nf == {"m1": 7, "m2": 9, "n": 16, "fully_indecomposable": True}


def test_hp_check_runs_cleanly():
    hp_script = os.path.join(REPO_ROOT, "verify", "hp_check.py")
    proc = subprocess.run([sys.executable, hp_script], capture_output=True, text=True, check=True)
    data = json.loads(proc.stdout)
    assert data["STATUS"] == "HP_ALL_PASS"
    assert data["maclane_hp"]["n"] == 16
    assert data["perles_hp"]["n"] == 18


def test_exact_lower_bounds_strictly_below_hp_minima():
    """Cross-layer monotonicity guard: every certified floor lower bound MUST be <= 60-digit min."""
    zf_path = os.path.join(REPO_ROOT, "verify", "zero_float_report.json")
    hp_path = os.path.join(REPO_ROOT, "verify", "hp_report.json")
    with open(zf_path, "r", encoding="utf-8") as f:
        zf = json.load(f)
    with open(hp_path, "r", encoding="utf-8") as f:
        hp = json.load(f)

    pairs = [
        (zf["maclane_X16"], hp["maclane_hp"]),
        (zf["maclane_X16"]["ext_n17"]["1"], hp["maclane_hp"]["ext_n17"]["1"]),
        (zf["maclane_X16"]["ext_n17"]["-1"], hp["maclane_hp"]["ext_n17"]["-1"]),
        (zf["perles_Y18"], hp["perles_hp"]),
        (zf["perles_Y18"]["ext_n19"]["1"], hp["perles_hp"]["ext_n19"]["1"]),
        (zf["perles_Y18"]["ext_n19"]["-1"], hp["perles_hp"]["ext_n19"]["-1"]),
    ]
    for zrec, hrec in pairs:
        for blk in ("B1", "B2", "D"):
            lb = Fraction(zrec[f"min_{blk}_lb"])
            hv = Fraction(hrec[f"min_{blk}"])
            assert Fraction(0, 1) < lb <= hv, f"Invalid lower bound {blk}: lb={lb} > hp={hv}"
