"""
60-digit high-precision mpmath verification suite (HP_ALL_PASS) for:
  "Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and
   ETR-Completeness of Orthogonal Support Realizability"

Explicitly constructs and verifies at 60 decimal working digits (reporting
entrywise max-norm ||M||_max = max_{i,j} |M_{ij}| residuals and 12-significant-digit
nonzero entry minima) for all six explicit witnesses:
  1. X_16 in U(16) (MacLane 8_3 Hermitian unitary, Tr=0)
  2. X_17^(+1), X_17^(-1) in U(17) (MacLane extensions, Tr=+1 and Tr=-1)
  3. Y_18 in O(18) (Perles 9-point, 9-line 28-incidence real symmetric orthogonal, Tr=0)
  4. Y_19^(+1), Y_19^(-1) in O(19) (Perles extensions, Tr=+1 and Tr=-1)
"""

import json
import os
import mpmath as mp
import sympy as sp

mp.mp.dps = 60


def to_mpf(expr):
    return mp.mpf(str(sp.N(expr, 65)))


def to_mpc(expr):
    expr = sp.expand(expr)
    return mp.mpc(to_mpf(sp.re(expr)), to_mpf(sp.im(expr)))


def cayley_mp(K_sp):
    n = K_sp.rows
    Q_sp = (sp.eye(n) - K_sp) * (sp.eye(n) + K_sp).inv()
    return mp.matrix([[to_mpf(Q_sp[i, j]) for j in range(n)] for i in range(n)])


def max_abs_diff(M1, M2):
    """Entrywise max-norm ||M1 - M2||_max = max_{i,j} |(M1 - M2)_{ij}|."""
    r, c = M1.rows, M1.cols
    return max(abs(M1[i, j] - M2[i, j]) for i in range(r) for j in range(c))


def check_pattern(M, Z, zero_tol=mp.mpf("1e-55"), nz_tol=mp.mpf("1e-4")):
    n = M.rows
    assert M.cols == n and len(Z) == n
    max_zero = mp.mpf("0")
    min_nz = mp.mpf("1e9")
    for i in range(n):
        for j in range(n):
            v = abs(M[i, j])
            if Z[i][j] == 0:
                if v > max_zero:
                    max_zero = v
            else:
                if v < min_nz:
                    min_nz = v
    assert max_zero < zero_tol, f"Zero entry too large: {max_zero}"
    assert min_nz > nz_tol, f"Nonzero entry too small: {min_nz}"
    return max_zero, min_nz


def build_Z_pattern(P, r, k):
    m1, m2 = len(P), len(P[0])
    n = m1 + m2 + k
    Z = [[0] * n for _ in range(n)]
    for i in range(m1):
        for j in range(m2):
            Z[i][j] = P[i][j]
        for j in range(m2, n):
            Z[i][j] = 1
    for i in range(m1, m1 + m2 - r):
        for j in range(m2):
            Z[i][j] = 1
    for i in range(m1 + m2 - r, n):
        for j in range(m2):
            Z[i][j] = 1
        for j in range(m2 + m1 - r, n):
            Z[i][j] = 1
    return Z


def verify_maclane_hp():
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    U_ml = sp.Matrix([
        [0, 1, -w], [0, 1, -w**2],
        [1, 0, -1], [1, 0, -w], [1, 0, -w**2],
        [1, -1, 0], [1, -w, 0], [1, -w**2, 0],
    ]).applyfunc(sp.expand)
    M_ml = sp.Matrix([[1, 1, 1], [1, 1, -2], [1, -2, 1]])
    G_ml = (U_ml.H * U_ml).applyfunc(sp.expand)
    w1 = sp.Matrix([sp.sqrt(3) + 1, 1, 1])
    w2 = sp.Matrix([1 - sp.sqrt(3), 1, 1])
    w3 = sp.Matrix([0, 1, -1])
    n1 = [sp.expand((vec.H * G_ml * vec)[0]) for vec in (w1, w2, w3)]
    W1_raw = (U_ml * sp.Matrix.hstack(w1, w2, w3)).applyfunc(sp.expand)

    ns_ml = U_ml.H.nullspace()
    orth_ml, n2 = [], []
    for v in ns_ml:
        wv = v.applyfunc(sp.expand)
        for ov, nrm2 in zip(orth_ml, n2):
            wv = (wv - sp.simplify((ov.H * wv)[0] / nrm2) * ov).applyfunc(sp.expand)
        orth_ml.append(wv)
        n2.append(sp.expand((wv.H * wv)[0]))
    V2 = sp.Matrix.hstack(*orth_ml)

    U1 = mp.matrix([[to_mpc(W1_raw[i, k]) / mp.sqrt(to_mpf(n1[k])) for k in range(3)] for i in range(8)])
    U2 = mp.matrix([[to_mpc(V2[i, k]) / mp.sqrt(to_mpf(n2[k])) for k in range(5)] for i in range(8)])
    Lam = mp.diag([mp.sqrt(3) / 4, -mp.sqrt(3) / 4, mp.mpf(1) / 2])
    Sq = mp.diag([mp.sqrt(13) / 4, mp.sqrt(13) / 4, mp.sqrt(3) / 2])
    A_ml_sp = (sp.Rational(1, 24) * U_ml * M_ml * U_ml.H).applyfunc(sp.expand)
    P_ml = [[0 if A_ml_sp[i, j] == 0 else 1 for j in range(8)] for i in range(8)]

    K1 = sp.Matrix([
        [0, 1, 2, -1, 1], [-1, 0, 1, 2, -1], [-2, -1, 0, 1, 2],
        [1, -2, -1, 0, 1], [-1, 1, -2, -1, 0],
    ]) * sp.Rational(1, 3)
    Q1 = cayley_mp(K1)
    K2 = sp.Matrix([[0, 1, 3], [-1, 0, 2], [-3, -2, 0]]) * sp.Rational(1, 2)
    Q2 = cayley_mp(K2)

    A = U1 * Lam * U1.transpose_conj()
    B1 = U2 * Q1
    B2 = U1 * Sq * Q2
    D = -Q2.T * Lam * Q2

    X16 = mp.zeros(16, 16)
    for i in range(8):
        for j in range(8):
            X16[i, j] = A[i, j]
        for j in range(5):
            X16[i, 8 + j] = B1[i, j]
            X16[8 + j, i] = mp.conj(B1[i, j])
        for j in range(3):
            X16[i, 13 + j] = B2[i, j]
            X16[13 + j, i] = mp.conj(B2[i, j])
    for i in range(3):
        for j in range(3):
            X16[13 + i, 13 + j] = D[i, j]

    herm_err = max_abs_diff(X16, X16.transpose_conj())
    unit_err = max_abs_diff(X16 * X16.transpose_conj(), mp.eye(16))
    tr_err = abs(sum(X16[i, i] for i in range(16)))
    Z16 = build_Z_pattern(P_ml, 3, 0)
    max_z, min_nz = check_pattern(X16, Z16)
    assert herm_err < mp.mpf("1e-55") and unit_err < mp.mpf("1e-55") and tr_err < mp.mpf("1e-55")

    min_B1_val = min(abs(B1[i, j]) for i in range(8) for j in range(5))
    min_B2_val = min(abs(B2[i, j]) for i in range(8) for j in range(3))
    min_D_val = min(abs(D[i, j]) for i in range(3) for j in range(3))

    K3_4 = sp.Matrix([
        [0, 1, 2, -2], [-1, 0, 3, 1], [-2, -3, 0, 2], [2, -1, -2, 0],
    ]) * sp.Rational(1, 3)
    Q3_4 = cayley_mp(K3_4)
    ext17 = {}
    for sign in (1, -1):
        X17 = mp.zeros(17, 17)
        B2_0 = mp.zeros(8, 4)
        U1Sq = U1 * Sq
        for i in range(8):
            for j in range(3):
                B2_0[i, j] = U1Sq[i, j]
        B2_4 = B2_0 * Q3_4
        Delta4 = mp.diag([-mp.sqrt(3) / 4, mp.sqrt(3) / 4, -mp.mpf(1) / 2, mp.mpf(sign)])
        D4 = Q3_4.T * Delta4 * Q3_4
        for i in range(8):
            for j in range(8):
                X17[i, j] = A[i, j]
            for j in range(5):
                X17[i, 8 + j] = B1[i, j]
                X17[8 + j, i] = mp.conj(B1[i, j])
            for j in range(4):
                X17[i, 13 + j] = B2_4[i, j]
                X17[13 + j, i] = mp.conj(B2_4[i, j])
        for i in range(4):
            for j in range(4):
                X17[13 + i, 13 + j] = D4[i, j]
        herr = max_abs_diff(X17, X17.transpose_conj())
        uerr = max_abs_diff(X17 * X17.transpose_conj(), mp.eye(17))
        terr = abs(sum(X17[i, i] for i in range(17)) - sign)
        mz, mnz = check_pattern(X17, build_Z_pattern(P_ml, 3, 1))
        assert herr < mp.mpf("1e-55") and uerr < mp.mpf("1e-55") and terr < mp.mpf("1e-55")
        ext17[str(sign)] = {
            "herm_err": mp.nstr(herr, 6),
            "unit_err": mp.nstr(uerr, 6),
            "tr_err": mp.nstr(terr, 6),
            "max_zero": mp.nstr(mz, 6),
            "min_B1": mp.nstr(min_B1_val, 15),
            "min_B2": mp.nstr(min(abs(B2_4[i, j]) for i in range(8) for j in range(4)), 15),
            "min_D": mp.nstr(min(abs(D4[i, j]) for i in range(4) for j in range(4)), 15),
            "min_nz": mp.nstr(mnz, 15),
        }

    return {
        "n": 16,
        "herm_err": mp.nstr(herm_err, 6),
        "unit_err": mp.nstr(unit_err, 6),
        "tr_err": mp.nstr(tr_err, 6),
        "max_zero": mp.nstr(max_z, 6),
        "min_nz": mp.nstr(min_nz, 15),
        "min_B1": mp.nstr(min_B1_val, 15),
        "min_B2": mp.nstr(min_B2_val, 15),
        "min_D": mp.nstr(min_D_val, 15),
        "ext_n17": ext17,
    }


def verify_perles_hp():
    phi = (1 + sp.sqrt(5)) / 2
    U_p = sp.Matrix([
        [0, 0, 1], [1, 0, 1], [phi, 1, 1], [1, phi, 1], [0, 1, 1],
        [1, -1, 0], [phi, 1, 0], [0, 1, 0], [1, 0, 0],
    ])
    M_p = sp.Matrix([[phi - 1, 0, 0], [0, 1, -1], [0, -1, 0]])
    w1 = sp.Matrix([1, 1, 2])
    q1 = sp.simplify((w1.T * M_p * w1)[0])
    w2 = (sp.Matrix([0, 1, 0]) - ((w1.T * M_p * sp.Matrix([0, 1, 0]))[0] / q1) * w1).applyfunc(sp.simplify)
    q2 = sp.simplify((w2.T * M_p * w2)[0])
    w3 = (M_p * w1).cross(M_p * w2).applyfunc(sp.simplify)
    q3 = sp.simplify((w3.T * M_p * w3)[0])
    lam = [sp.Rational(-3, 5), sp.Rational(4, 5), sp.Rational(3, 5)]
    a = [sp.simplify(lam[k] / qk) for k, qk in enumerate((q1, q2, q3))]
    d_exact = [
        sp.Rational(453, 760) - sp.Rational(13, 760) * sp.sqrt(5),
        sp.Rational(197, 836) + sp.Rational(157, 836) * sp.sqrt(5),
        sp.Rational(-303, 760) + sp.Rational(207, 760) * sp.sqrt(5),
        sp.Rational(3, 38) - sp.Rational(3, 380) * sp.sqrt(5),
        sp.Rational(502, 1045) - sp.Rational(843, 4180) * sp.sqrt(5),
        sp.Rational(367, 2090) - sp.Rational(233, 4180) * sp.sqrt(5),
        sp.Rational(1, 20), sp.Rational(1, 20), sp.Rational(1, 20),
    ]
    W_eig = (U_p * M_p * sp.Matrix.hstack(w1, w2, w3)).applyfunc(sp.expand)
    N1 = [sp.expand(a[k] * qk**2) for k, qk in enumerate((q1, q2, q3))]
    inv_d = [sp.simplify(1 / di) for di in d_exact]
    ns_p = U_p.T.nullspace()
    orth_p, nrms_p = [], []
    for v in ns_p:
        wv = v.applyfunc(sp.expand)
        for ov, nrm2 in zip(orth_p, nrms_p):
            ip = sp.expand(sum(inv_d[i] * ov[i] * wv[i] for i in range(9)))
            wv = (wv - sp.simplify(ip / nrm2) * ov).applyfunc(sp.expand)
        orth_p.append(wv)
        nrms_p.append(sp.expand(sum(inv_d[i] * wv[i] * wv[i] for i in range(9))))
    V2 = sp.Matrix.hstack(*orth_p)

    A_raw = (U_p * M_p * U_p.T).applyfunc(sp.expand)
    P_p = [[0 if A_raw[i, j] == 0 else 1 for j in range(9)] for i in range(9)]

    d_mp = [to_mpf(di) for di in d_exact]
    U1 = mp.matrix([[mp.sqrt(d_mp[i]) * to_mpf(W_eig[i, k]) / mp.sqrt(to_mpf(N1[k])) for k in range(3)] for i in range(9)])
    U2 = mp.matrix([[to_mpf(V2[i, k]) / mp.sqrt(d_mp[i] * to_mpf(nrms_p[k])) for k in range(6)] for i in range(9)])
    Lam = mp.diag([mp.mpf(-3) / 5, mp.mpf(4) / 5, mp.mpf(3) / 5])
    Sq = mp.diag([mp.mpf(4) / 5, mp.mpf(3) / 5, mp.mpf(4) / 5])

    K1_p = sp.Matrix([
        [0, 1, 2, -1, 1, 2], [-1, 0, 1, 2, -1, 1], [-2, -1, 0, 1, 2, -1],
        [1, -2, -1, 0, 1, 2], [-1, 1, -2, -1, 0, 1], [-2, -1, 1, -2, -1, 0],
    ]) * sp.Rational(1, 3)
    Q1 = cayley_mp(K1_p)
    Q2 = cayley_mp(sp.Matrix([[0, 1, 3], [-1, 0, 2], [-3, -2, 0]]) * sp.Rational(1, 2))

    A = U1 * Lam * U1.T
    B1 = U2 * Q1
    B2 = U1 * Sq * Q2
    D = -Q2.T * Lam * Q2

    Y18 = mp.zeros(18, 18)
    for i in range(9):
        for j in range(9):
            Y18[i, j] = A[i, j]
        for j in range(6):
            Y18[i, 9 + j] = B1[i, j]
            Y18[9 + j, i] = B1[i, j]
        for j in range(3):
            Y18[i, 15 + j] = B2[i, j]
            Y18[15 + j, i] = B2[i, j]
    for i in range(3):
        for j in range(3):
            Y18[15 + i, 15 + j] = D[i, j]

    sym_err = max_abs_diff(Y18, Y18.T)
    orth_err = max_abs_diff(Y18 * Y18.T, mp.eye(18))
    tr_err = abs(sum(Y18[i, i] for i in range(18)))
    Z18 = build_Z_pattern(P_p, 3, 0)
    max_z, min_nz = check_pattern(Y18, Z18)
    assert sym_err < mp.mpf("1e-55") and orth_err < mp.mpf("1e-55") and tr_err < mp.mpf("1e-55")

    min_B1_val = min(abs(B1[i, j]) for i in range(9) for j in range(6))
    min_B2_val = min(abs(B2[i, j]) for i in range(9) for j in range(3))
    min_D_val = min(abs(D[i, j]) for i in range(3) for j in range(3))

    K3_4 = sp.Matrix([
        [0, 1, 2, -2], [-1, 0, 3, 1], [-2, -3, 0, 2], [2, -1, -2, 0],
    ]) * sp.Rational(1, 3)
    Q3_4 = cayley_mp(K3_4)
    ext19 = {}
    for sign in (1, -1):
        Y19 = mp.zeros(19, 19)
        B2_0 = mp.zeros(9, 4)
        U1Sq = U1 * Sq
        for i in range(9):
            for j in range(3):
                B2_0[i, j] = U1Sq[i, j]
        B2_4 = B2_0 * Q3_4
        Delta4 = mp.diag([mp.mpf(3) / 5, mp.mpf(-4) / 5, mp.mpf(-3) / 5, mp.mpf(sign)])
        D4 = Q3_4.T * Delta4 * Q3_4
        for i in range(9):
            for j in range(9):
                Y19[i, j] = A[i, j]
            for j in range(6):
                Y19[i, 9 + j] = B1[i, j]
                Y19[9 + j, i] = B1[i, j]
            for j in range(4):
                Y19[i, 15 + j] = B2_4[i, j]
                Y19[15 + j, i] = B2_4[i, j]
        for i in range(4):
            for j in range(4):
                Y19[15 + i, 15 + j] = D4[i, j]
        serr = max_abs_diff(Y19, Y19.T)
        oerr = max_abs_diff(Y19 * Y19.T, mp.eye(19))
        terr = abs(sum(Y19[i, i] for i in range(19)) - sign)
        mz, mnz = check_pattern(Y19, build_Z_pattern(P_p, 3, 1))
        assert serr < mp.mpf("1e-55") and oerr < mp.mpf("1e-55") and terr < mp.mpf("1e-55")
        ext19[str(sign)] = {
            "sym_err": mp.nstr(serr, 6),
            "orth_err": mp.nstr(oerr, 6),
            "tr_err": mp.nstr(terr, 6),
            "max_zero": mp.nstr(mz, 6),
            "min_B1": mp.nstr(min_B1_val, 15),
            "min_B2": mp.nstr(min(abs(B2_4[i, j]) for i in range(9) for j in range(4)), 15),
            "min_D": mp.nstr(min(abs(D4[i, j]) for i in range(4) for j in range(4)), 15),
            "min_nz": mp.nstr(mnz, 15),
        }

    return {
        "n": 18,
        "sym_err": mp.nstr(sym_err, 6),
        "orth_err": mp.nstr(orth_err, 6),
        "tr_err": mp.nstr(tr_err, 6),
        "max_zero": mp.nstr(max_z, 6),
        "min_nz": mp.nstr(min_nz, 15),
        "min_B1": mp.nstr(min_B1_val, 15),
        "min_B2": mp.nstr(min_B2_val, 15),
        "min_D": mp.nstr(min_D_val, 15),
        "ext_n19": ext19,
    }


def main():
    ml = verify_maclane_hp()
    pr = verify_perles_hp()
    out = {"dps": mp.mp.dps, "maclane_hp": ml, "perles_hp": pr, "STATUS": "HP_ALL_PASS"}
    print(json.dumps(out, indent=2))
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hp_report.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
