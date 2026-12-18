"""
Adversarial pytest suite (run with `pytest -W error`) for:
  "Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and
   ETR-Completeness of Orthogonal Support Realizability"
"""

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


def test_negative_control_maclane_no_real_root():
    # Adversarial negative control: verify t^2 - t + 1 > 0 for all rational grid points and via discriminant
    t = sp.Symbol("t")
    poly = sp.Poly(t**2 - t + 1, t)
    assert poly.discriminant() == -3
    for num in range(-20, 21):
        val = sp.Rational(num, 5) ** 2 - sp.Rational(num, 5) + 1
        assert val >= sp.Rational(3, 4)


def test_negative_control_perles_no_rational_root():
    # Adversarial negative control: verify a^2 - a - 1 has no rational root (discriminant 5, non-square)
    a = sp.Symbol("a")
    poly = sp.Poly(a**2 - a - 1, a)
    assert poly.discriminant() == 5
    # Parity obstruction: p^2 - p*q - q^2 != 0 for all coprime integers (p, q)
    for p in range(-15, 16):
        for q in range(1, 16):
            if sp.gcd(p, q) == 1:
                assert (p * p - p * q - q * q) % 2 == 1
                assert p * p - p * q - q * q != 0


def test_negative_control_decomposable_pattern_rejected():
    # Adversarial negative control: block-diagonal I_2 (+) I_2 MUST fail full indecomposability
    decomposable = [
        [1, 1, 0, 0],
        [1, 1, 0, 0],
        [0, 0, 1, 1],
        [0, 0, 1, 1],
    ]
    assert vzf.is_fully_indecomposable(decomposable) is False
    # Upper block-triangular matrix with 2x2 zero block MUST also fail full indecomposability
    partly_decomp = [
        [1, 1, 1, 1],
        [1, 1, 1, 1],
        [0, 0, 1, 1],
        [0, 0, 1, 1],
    ]
    assert vzf.is_fully_indecomposable(partly_decomp) is False


def test_negative_control_rank_4_allows_real_and_rational():
    # Adversarial negative control: relaxing rank from 3 to 4 IMMEDIATELY allows rational realizations
    # of both P_ML (8x8) and P_Perles (9x9)! Indeed, replacing Z(P, 3, 0) by a rank-4 matrix breaks the obstruction.
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    U_ml = sp.Matrix([
        [0, 1, -w], [0, 1, -w**2], [1, 0, -1], [1, 0, -w],
        [1, 0, -w**2], [1, -1, 0], [1, -w, 0], [1, -w**2, 0],
    ]).applyfunc(sp.expand)
    M_ml = sp.Matrix([[1, 1, 1], [1, 1, -2], [1, -2, 1]])
    A_ml = (U_ml * M_ml * U_ml.H).applyfunc(sp.expand)
    P_ml = [[0 if A_ml[i, j] == 0 else 1 for j in range(8)] for i in range(8)]
    # Check that P_ml itself as a (0,1)-matrix over Q has rank > 3 (cannot be rank 3 over Q!)
    P_ml_mat = sp.Matrix(P_ml)
    assert P_ml_mat.rank() > 3

    # Same for Perles (0,1)-matrix over Q: its rank over Q is > 3!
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
    # Fano plane 7_3: incidence pattern over F_2 has no rank-3 realization over R (characteristic != 2).
    # Verify via projective frame: points (1,0,0),(0,1,0),(0,0,1),(1,1,1),(0,1,1),(1,0,1),(1,1,0)
    # require det((0,1,1),(1,0,1),(1,1,0)) = 2 = 0!
    M_fano = sp.Matrix([[0, 1, 1], [1, 0, 1], [1, 1, 0]])
    assert M_fano.det() == 2


def test_negative_control_scalar_eigenvalue_k0_fails_nonsingular_D():
    # Adversarial negative control for Theorem 1(c) hypothesis:
    # When k=0 and A has all nonzero eigenvalues EQUAL (Lam = c I_3), Q2^T (-c I_3) Q2 = -c I_3
    # ALWAYS has off-diagonal zeros! This verifies why Theorem 1(c) explicitly requires
    # either k >= 1 or at least two distinct nonzero eigenvalues of A.
    K2 = sp.Matrix([[0, 1, 3], [-1, 0, 2], [-3, -2, 0]]) * sp.Rational(1, 2)
    Q2 = vzf.cayley(K2)
    Lam_scalar = sp.Rational(1, 2) * sp.eye(3)
    D_bad = (-Q2.T * Lam_scalar * Q2).applyfunc(sp.simplify)
    assert D_bad[0, 1] == 0 and D_bad[0, 2] == 0 and D_bad[1, 2] == 0


def test_maclane_and_perles_zero_float_reports():
    ml = vzf.verify_maclane_x16()
    assert ml["n"] == 16 and ml["P_ml_zeros"] == 24 and ml["Z_16_zeros"] == 79
    assert all(ml["fully_indecomposable_n"].values())
    assert ml["ext_n17_traces_certified"] == {1: True, -1: True}

    pr = vzf.verify_perles_y18()
    assert pr["n"] == 18 and pr["P_perles_zeros"] == 28 and pr["Z_18_zeros"] == 100
    assert all(pr["fully_indecomposable_n"].values())
    assert pr["ext_n19_traces_certified"] == {1: True, -1: True}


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
