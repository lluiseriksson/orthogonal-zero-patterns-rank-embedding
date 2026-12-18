"""
Zero-float exact algebraic & integer-bracketed interval verification suite for:
  "Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and
   ETR-Completeness of Orthogonal Support Realizability"

AST audit target: (0 float calls, 0 float literals, 0 float-module imports).
All unnormalized algebraic identities are proved over Q, Q(sqrt(3), i), and Q(sqrt(5));
all strict non-vanishing lower bounds for normalized radical entries use outward-rounded
pure-integer Fraction intervals bracketed via exact integer square roots at scale 10^35,
and every exported decimal lower bound uses exact integer floor truncation (strictly <=
the interval lower endpoint).
"""

import ast
import json
import os
from fractions import Fraction
import sympy as sp


# ---------------------------------------------------------------------------
# 0. Pure-Integer Square Root, Outward-Rounded Intervals & Exact Floor Format
# ---------------------------------------------------------------------------

def int_isqrt(n: int) -> int:
    """Exact floor(sqrt(n)) for integer n >= 0 using pure integer Newton iteration."""
    if n < 0:
        raise ValueError("int_isqrt requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def floor_decimal_str(q: Fraction, decimals: int = 12) -> str:
    """
    Exact outward-safe decimal floor string with `decimals` fractional digits.
    Guarantees 0 < Fraction(result) <= q strictly by integer floor division.
    """
    assert q > 0
    scale = 10 ** decimals
    scaled = (q.numerator * scale) // q.denominator
    assert scaled > 0, f"Lower bound {q} too small for {decimals} decimal places"
    assert Fraction(scaled, scale) <= q
    whole = scaled // scale
    frac = scaled % scale
    return f"{whole}.{frac:0{decimals}d}"


class IVal:
    """Closed rational interval [lo, hi] using exact fractions.Fraction."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction | None = None):
        if hi is None:
            hi = lo
        assert isinstance(lo, Fraction) and isinstance(hi, Fraction)
        assert lo <= hi
        self.lo = lo
        self.hi = hi

    def __add__(self, other: "IVal") -> "IVal":
        return IVal(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "IVal") -> "IVal":
        return IVal(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "IVal":
        return IVal(-self.hi, -self.lo)

    def __mul__(self, other: "IVal") -> "IVal":
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return IVal(min(prods), max(prods))

    def inv(self) -> "IVal":
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("Interval contains zero")
        return IVal(Fraction(1, 1) / self.hi, Fraction(1, 1) / self.lo)

    def __truediv__(self, other: "IVal") -> "IVal":
        return self * other.inv()

    def abs_lower(self) -> Fraction:
        if self.lo > 0:
            return self.lo
        if self.hi < 0:
            return -self.hi
        return Fraction(0, 1)


def ival_sqrt_frac(q: Fraction, scale_pow10: int = 35) -> IVal:
    """Certified rational interval [lo, hi] enclosing sqrt(q) for Fraction q > 0."""
    assert q > 0
    S = 10 ** scale_pow10
    big = q.numerator * q.denominator * S * S
    r = int_isqrt(big)
    den = q.denominator * S
    lo = Fraction(r, den)
    hi = Fraction(r + 1, den)
    assert lo * lo <= q <= hi * hi
    return IVal(lo, hi)


def ival_sqrt(iv: IVal, scale_pow10: int = 35) -> IVal:
    """Certified rational interval enclosing sqrt([lo, hi]) for lo > 0."""
    assert iv.lo > 0
    lo_iv = ival_sqrt_frac(iv.lo, scale_pow10)
    hi_iv = ival_sqrt_frac(iv.hi, scale_pow10)
    return IVal(lo_iv.lo, hi_iv.hi)


def frac_from_sympy(r) -> Fraction:
    r = sp.Rational(r)
    return Fraction(int(r.p), int(r.q))


def eval_qsqrt_d(expr, d_int: int, sqrt_d_iv: IVal) -> IVal:
    """Exact interval evaluation of r + s*sqrt(d_int) for r, s in Q."""
    expr = sp.expand(expr)
    sd = sp.sqrt(d_int)
    r = expr.subs(sd, 0)
    s = sp.simplify((expr - r) / sd)
    assert r.is_Rational and s.is_Rational, f"Not in Q(sqrt({d_int})): {expr}"
    return IVal(frac_from_sympy(r)) + IVal(frac_from_sympy(s)) * sqrt_d_iv


def cert_pos_qsqrt(expr, d_int: int) -> bool:
    """Zero-float algebraic positivity test for r + s*sqrt(d_int) > 0."""
    expr = sp.expand(expr)
    sd = sp.sqrt(d_int)
    r = expr.subs(sd, 0)
    s = sp.simplify((expr - r) / sd)
    assert r.is_Rational and s.is_Rational
    rf, sf = frac_from_sympy(r), frac_from_sympy(s)
    if rf >= 0 and sf >= 0:
        return rf > 0 or sf > 0
    if rf <= 0 and sf <= 0:
        return False
    if rf > 0 and sf < 0:
        return rf * rf > d_int * sf * sf
    return d_int * sf * sf > rf * rf


def cayley(K: sp.Matrix) -> sp.Matrix:
    """Exact rational Cayley transform (I - K)(I + K)^{-1} in SO(n, Q)."""
    n = K.rows
    assert K.cols == n and K + K.T == sp.zeros(n)
    Q = (sp.eye(n) - K) * (sp.eye(n) + K).inv()
    assert Q.T * Q == sp.eye(n) and Q.det() == 1
    return Q


# ---------------------------------------------------------------------------
# 1. Self-AST Audit (guarantees 0 floats, 0 float literals, 0 float imports)
# ---------------------------------------------------------------------------

def ast_audit_self(path: str) -> tuple[int, int, int]:
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src)
    float_calls = 0
    float_lits = 0
    float_imports = 0
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in ("evalf", "n"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                float_imports += 1
    return (float_calls, float_lits, float_imports)


# ---------------------------------------------------------------------------
# 2. Full Indecomposability Checker via Maximum Bipartite Matching
# ---------------------------------------------------------------------------

def is_fully_indecomposable(P: list[list[int]]) -> bool:
    """
    Exact Brualdi-Ryser criterion: a square (0,1)-matrix P of order n >= 2 is
    fully indecomposable iff it has a perfect matching M and the alternating
    digraph induced by M is strongly connected.
    """
    n = len(P)
    assert all(len(row) == n for row in P)
    match_r = [-1] * n

    def dfs(u: int, seen: list[bool]) -> bool:
        for v in range(n):
            if P[u][v] and not seen[v]:
                seen[v] = True
                if match_r[v] == -1 or dfs(match_r[v], seen):
                    match_r[v] = u
                    return True
        return False

    for u in range(n):
        if not dfs(u, [False] * n):
            return False
    match_l = [0] * n
    for v, u in enumerate(match_r):
        match_l[u] = v
    adj = [[w for w in range(n) if w != u and P[u][match_l[w]] == 1] for u in range(n)]
    radj = [[u for u in range(n) if u != w and P[u][match_l[w]] == 1] for w in range(n)]

    def reachable(g: list[list[int]]) -> int:
        vis = [False] * n
        stack = [0]
        vis[0] = True
        while stack:
            cur = stack.pop()
            for nxt in g[cur]:
                if not vis[nxt]:
                    vis[nxt] = True
                    stack.append(nxt)
        return sum(1 for x in vis if x)

    return reachable(adj) == n and reachable(radj) == n


def build_Z_pattern(P: list[list[int]], r: int, k: int) -> list[list[int]]:
    m1 = len(P)
    m2 = len(P[0])
    n = m1 + m2 + k
    Z = [[0] * n for _ in range(n)]
    for i in range(m1):
        for j in range(m2):
            Z[i][j] = P[i][j]
    for i in range(m1):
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


# ---------------------------------------------------------------------------
# 3. Verify Elementary Algebraic Obstructions (Lemmas 4.1 and 5.1)
# ---------------------------------------------------------------------------

def verify_algebraic_obstructions():
    t = sp.Symbol("t")
    u0 = sp.Matrix([1, 0, 0])
    u2 = sp.Matrix([0, 1, 0])
    u3 = sp.Matrix([0, 0, 1])
    u1 = sp.Matrix([1, 1, 1])
    v2 = sp.Matrix([1, 0, 0])
    v6 = sp.Matrix([0, 1, 0])
    v4 = sp.Matrix([0, 0, 1])
    v3 = sp.Matrix([1, 0, -1])
    v1 = sp.Matrix([1, -1, 0])
    u7 = sp.Matrix([1, 1, 0])
    u4 = sp.Matrix([0, 1, t])
    v0 = sp.Matrix([0, t, -1])
    u6 = sp.Matrix([t, 1, t])
    v7 = sp.Matrix([1 - t, t, -1])
    u5 = sp.Matrix([1, 0, 1 - t])
    assert v3.dot(u1) == 0 and v3.dot(u2) == 0 and v3.dot(u6) == 0
    assert v1.dot(u1) == 0 and v1.dot(u3) == 0 and v1.dot(u7) == 0
    assert v4.dot(u0) == 0 and v4.dot(u2) == 0 and v4.dot(u7) == 0
    assert v2.dot(u2) == 0 and v2.dot(u3) == 0 and v2.dot(u4) == 0
    assert v0.dot(u0) == 0 and v0.dot(u4) == 0 and v0.dot(u6) == 0
    assert v7.dot(u1) == 0 and v7.dot(u4) == 0 and v7.dot(u5) == 0
    assert v6.dot(u0) == 0 and v6.dot(u3) == 0 and v6.dot(u5) == 0
    det_ml = sp.expand(sp.Matrix([u5.T, u6.T, u7.T]).det())
    assert det_ml == -(t**2 - t + 1)
    assert sp.expand(4 * (t**2 - t + 1) - ((2 * t - 1) ** 2 + 3)) == 0

    a, b = sp.symbols("a b")
    p5 = sp.Matrix([1, -1, 0])
    p2 = sp.Matrix([a, 1, 1])
    p3 = sp.Matrix([1, b, 1])
    det_p1 = sp.expand(sp.Matrix([p2.T, p3.T, p5.T]).det())
    assert det_p1 == a - b
    p3_sub = p3.subs(b, a)
    p4 = sp.Matrix([0, 1, 1])
    p6 = sp.Matrix([a, 1, 0])
    det_p2 = sp.expand(sp.Matrix([p3_sub.T, p4.T, p6.T]).det())
    assert det_p2 == a**2 - a - 1

    # Direct projective-frame elimination on P_Perles[(8,7,4),(8,7,4)] = I_3
    u2_p = sp.Matrix([a, 0, 1])
    u3_p = sp.Matrix([1, b, 1])
    u5_p = sp.Matrix([1, 1, 0])
    v5_p = sp.Matrix([1, a, 0])
    eq1_p = sp.expand(u3_p.dot(v5_p))
    eq2_p = sp.expand(sp.Matrix([u2_p.T, u3_p.T, u5_p.T]).det())
    assert eq1_p == a * b + 1 and eq2_p == 1 - a - b
    assert sp.expand(a * eq2_p + eq1_p) == -(a**2 - a - 1)
    return {
        "maclane_det_poly": str(det_ml),
        "perles_det1_poly": str(det_p1),
        "perles_det2_poly": str(det_p2),
        "perles_frame_eq1": str(eq1_p),
        "perles_frame_eq2": str(eq2_p),
    }


# ---------------------------------------------------------------------------
# 4. Exact Zero-Float Verification of MacLane X_16 and X_17^(+/-1)
# ---------------------------------------------------------------------------

def verify_maclane_x16():
    sqrt3_iv = ival_sqrt_frac(Fraction(3, 1), 35)
    sqrt13_iv = ival_sqrt_frac(Fraction(13, 1), 35)

    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    U_ml = sp.Matrix([
        [0, 1, -w],
        [0, 1, -w**2],
        [1, 0, -1],
        [1, 0, -w],
        [1, 0, -w**2],
        [1, -1, 0],
        [1, -w, 0],
        [1, -w**2, 0],
    ]).applyfunc(sp.expand)

    # Disjoint basis determinant verification (Theorem 4.2)
    det_b1 = sp.expand(U_ml.extract([0, 2, 5], [0, 1, 2]).det())
    det_b2 = sp.expand(U_ml.extract([1, 3, 6], [0, 1, 2]).det())
    assert sp.expand(det_b1 - (w - 1)) == 0 and det_b1 != 0
    assert sp.expand(det_b2 - (1 - w)) == 0 and det_b2 != 0

    M_ml = sp.Matrix([[1, 1, 1], [1, 1, -2], [1, -2, 1]])
    G_ml = (U_ml.H * U_ml).applyfunc(sp.expand)
    assert G_ml == sp.Matrix([[6, 0, 0], [0, 5, 1], [0, 1, 5]])
    assert M_ml * G_ml == G_ml * M_ml

    w1 = sp.Matrix([sp.sqrt(3) + 1, 1, 1])
    w2 = sp.Matrix([1 - sp.sqrt(3), 1, 1])
    w3 = sp.Matrix([0, 1, -1])
    n1 = [sp.expand((vec.H * G_ml * vec)[0]) for vec in (w1, w2, w3)]
    assert n1 == [12 * sp.sqrt(3) + 36, 36 - 12 * sp.sqrt(3), 8]
    assert all(cert_pos_qsqrt(val, 3) for val in n1)

    W1_raw = (U_ml * sp.Matrix.hstack(w1, w2, w3)).applyfunc(sp.expand)
    assert (W1_raw.H * W1_raw).applyfunc(sp.expand) == sp.diag(*n1)

    Lam = sp.diag(sp.sqrt(3) / 4, -sp.sqrt(3) / 4, sp.Rational(1, 2))
    Sq = sp.diag(sp.sqrt(13) / 4, sp.sqrt(13) / 4, sp.sqrt(3) / 2)
    assert (Lam**2 + Sq**2).applyfunc(sp.expand) == sp.eye(3)

    A_ml = (sp.Rational(1, 24) * U_ml * M_ml * U_ml.H).applyfunc(sp.expand)
    assert A_ml == A_ml.H
    N1_inv_Lam = sp.diag(*[sp.simplify(Lam[k, k] / n1[k]) for k in range(3)])
    assert (A_ml - W1_raw * N1_inv_Lam * W1_raw.H).applyfunc(sp.expand) == sp.zeros(8)

    P_ml = [[0 if A_ml[i, j] == 0 else 1 for j in range(8)] for i in range(8)]
    assert all(P_ml[i][j] == P_ml[j][i] for i in range(8) for j in range(8))
    zeros_ml = sum(1 - P_ml[i][j] for i in range(8) for j in range(8))
    assert zeros_ml == 24 and all(sum(1 - r[j] for j in range(8)) == 3 for r in P_ml)

    ns_ml = U_ml.H.nullspace()
    assert len(ns_ml) == 5
    orth_ml = []
    n2 = []
    for v in ns_ml:
        wv = v.applyfunc(sp.expand)
        for ov, nrm2 in zip(orth_ml, n2):
            coeff = sp.simplify((ov.H * wv)[0] / nrm2)
            wv = (wv - coeff * ov).applyfunc(sp.expand)
        nrm2 = sp.expand((wv.H * wv)[0])
        assert nrm2.is_Rational and nrm2 > 0
        orth_ml.append(wv)
        n2.append(nrm2)
    V2 = sp.Matrix.hstack(*orth_ml)
    assert (V2.H * V2).applyfunc(sp.expand) == sp.diag(*n2)
    assert (W1_raw.H * V2).applyfunc(sp.expand) == sp.zeros(3, 5)
    N1_inv = sp.diag(*[sp.simplify(1 / val) for val in n1])
    N2_inv = sp.diag(*[sp.Rational(1, 1) / val for val in n2])
    assert (W1_raw * N1_inv * W1_raw.H + V2 * N2_inv * V2.H - sp.eye(8)).applyfunc(sp.expand) == sp.zeros(8)

    K1 = sp.Matrix([
        [0, 1, 2, -1, 1],
        [-1, 0, 1, 2, -1],
        [-2, -1, 0, 1, 2],
        [1, -2, -1, 0, 1],
        [-1, 1, -2, -1, 0],
    ]) * sp.Rational(1, 3)
    Q1 = cayley(K1)
    K2 = sp.Matrix([[0, 1, 3], [-1, 0, 2], [-3, -2, 0]]) * sp.Rational(1, 2)
    Q2 = cayley(K2)

    D_ml = (-Q2.T * Lam * Q2).applyfunc(sp.expand)
    assert D_ml == D_ml.T
    min_D_lb = None
    for i in range(3):
        for j in range(3):
            iv = eval_qsqrt_d(D_ml[i, j], 3, sqrt3_iv)
            lb = iv.abs_lower()
            assert lb > 0, f"D_ml[{i},{j}] not certified nonzero"
            if min_D_lb is None or lb < min_D_lb:
                min_D_lb = lb

    def to_complex_iv(expr) -> tuple[IVal, IVal]:
        expr = sp.expand(expr)
        re_p = sp.expand(sp.re(expr))
        im_p = sp.expand(sp.im(expr))
        return (eval_qsqrt_d(re_p, 3, sqrt3_iv), eval_qsqrt_d(im_p, 3, sqrt3_iv))

    inv_sqrt_n2 = [ival_sqrt_frac(frac_from_sympy(val), 35).inv() for val in n2]
    min_B1_lb = None
    for i in range(8):
        for j in range(5):
            re_acc = IVal(Fraction(0, 1))
            im_acc = IVal(Fraction(0, 1))
            for k in range(5):
                r_iv, i_iv = to_complex_iv(V2[i, k])
                coeff = inv_sqrt_n2[k] * IVal(frac_from_sympy(Q1[k, j]))
                re_acc = re_acc + r_iv * coeff
                im_acc = im_acc + i_iv * coeff
            lb_sq = re_acc.abs_lower() ** 2 + im_acc.abs_lower() ** 2
            assert lb_sq > 0, f"B1_ml[{i},{j}] not certified nonzero"
            lb = ival_sqrt_frac(lb_sq, 25).lo
            if min_B1_lb is None or lb < min_B1_lb:
                min_B1_lb = lb

    sq_ivs = [sqrt13_iv / IVal(Fraction(4, 1)), sqrt13_iv / IVal(Fraction(4, 1)), sqrt3_iv / IVal(Fraction(2, 1))]
    inv_sqrt_n1 = [ival_sqrt(eval_qsqrt_d(val, 3, sqrt3_iv), 35).inv() for val in n1]
    min_B2_lb = None
    for i in range(8):
        for j in range(3):
            re_acc = IVal(Fraction(0, 1))
            im_acc = IVal(Fraction(0, 1))
            for k in range(3):
                r_iv, i_iv = to_complex_iv(W1_raw[i, k])
                coeff = inv_sqrt_n1[k] * sq_ivs[k] * IVal(frac_from_sympy(Q2[k, j]))
                re_acc = re_acc + r_iv * coeff
                im_acc = im_acc + i_iv * coeff
            lb_sq = re_acc.abs_lower() ** 2 + im_acc.abs_lower() ** 2
            assert lb_sq > 0, f"B2_ml[{i},{j}] not certified nonzero"
            lb = ival_sqrt_frac(lb_sq, 25).lo
            if min_B2_lb is None or lb < min_B2_lb:
                min_B2_lb = lb

    fi_ml = {}
    for k in range(5):
        Zk = build_Z_pattern(P_ml, 3, k)
        ok = is_fully_indecomposable(Zk)
        assert ok
        fi_ml[16 + k] = ok

    K3_4 = sp.Matrix([
        [0, 1, 2, -2],
        [-1, 0, 3, 1],
        [-2, -3, 0, 2],
        [2, -1, -2, 0],
    ]) * sp.Rational(1, 3)
    Q3_4 = cayley(K3_4)

    # Certified B2 lower bound for n=17 (identical for Tr=+1 and Tr=-1)
    min_B2_17_lb = None
    for i in range(8):
        for j in range(4):
            re_acc = IVal(Fraction(0, 1))
            im_acc = IVal(Fraction(0, 1))
            for k in range(3):
                r_iv, i_iv = to_complex_iv(W1_raw[i, k])
                coeff = inv_sqrt_n1[k] * sq_ivs[k] * IVal(frac_from_sympy(Q3_4[k, j]))
                re_acc = re_acc + r_iv * coeff
                im_acc = im_acc + i_iv * coeff
            lb_sq = re_acc.abs_lower() ** 2 + im_acc.abs_lower() ** 2
            assert lb_sq > 0
            lb = ival_sqrt_frac(lb_sq, 25).lo
            if min_B2_17_lb is None or lb < min_B2_17_lb:
                min_B2_17_lb = lb

    ext17_cert = {}
    for sign in (1, -1):
        Delta4 = sp.diag(-sp.sqrt(3) / 4, sp.sqrt(3) / 4, -sp.Rational(1, 2), sp.Integer(sign))
        D4 = (Q3_4.T * Delta4 * Q3_4).applyfunc(sp.expand)
        min_D17_lb = None
        for i in range(4):
            for j in range(4):
                lb = eval_qsqrt_d(D4[i, j], 3, sqrt3_iv).abs_lower()
                assert lb > 0
                if min_D17_lb is None or lb < min_D17_lb:
                    min_D17_lb = lb
        ext17_cert[str(sign)] = {
            "min_B1_lb": floor_decimal_str(min_B1_lb, 12),
            "min_B2_lb": floor_decimal_str(min_B2_17_lb, 12),
            "min_D_lb": floor_decimal_str(min_D17_lb, 12),
        }

    return {
        "n": 16,
        "P_ml_zeros": zeros_ml,
        "Z_16_zeros": sum(1 - build_Z_pattern(P_ml, 3, 0)[i][j] for i in range(16) for j in range(16)),
        "Z_17_zeros": sum(1 - build_Z_pattern(P_ml, 3, 1)[i][j] for i in range(17) for j in range(17)),
        "min_B1_lb": floor_decimal_str(min_B1_lb, 12),
        "min_B2_lb": floor_decimal_str(min_B2_lb, 12),
        "min_D_lb": floor_decimal_str(min_D_lb, 12),
        "fully_indecomposable_n": fi_ml,
        "ext_n17": ext17_cert,
    }


# ---------------------------------------------------------------------------
# 5. Exact Zero-Float Verification of Perles Y_18 and Y_19^(+/-1)
#    (Perles 9-point, 9-line non-rational configuration with 28 incidences)
# ---------------------------------------------------------------------------

def verify_perles_y18():
    sqrt5_iv = ival_sqrt_frac(Fraction(5, 1), 35)
    phi = (1 + sp.sqrt(5)) / 2
    U_p = sp.Matrix([
        [0, 0, 1],
        [1, 0, 1],
        [phi, 1, 1],
        [1, phi, 1],
        [0, 1, 1],
        [1, -1, 0],
        [phi, 1, 0],
        [0, 1, 0],
        [1, 0, 0],
    ])

    # Disjoint basis determinant verification (Theorem 5.2)
    det_p_b1 = sp.expand(U_p.extract([0, 7, 8], [0, 1, 2]).det())
    det_p_b2 = sp.expand(U_p.extract([1, 4, 6], [0, 1, 2]).det())
    assert det_p_b1 == -1 and det_p_b1 != 0
    assert sp.expand(det_p_b2 - (-1 - phi)) == 0 and det_p_b2 != 0

    M_p = sp.Matrix([
        [phi - 1, 0, 0],
        [0, 1, -1],
        [0, -1, 0],
    ])

    w1 = sp.Matrix([1, 1, 2])
    q1 = sp.simplify((w1.T * M_p * w1)[0])
    w2_seed = sp.Matrix([0, 1, 0])
    w2 = (w2_seed - ((w1.T * M_p * w2_seed)[0] / q1) * w1).applyfunc(sp.simplify)
    q2 = sp.simplify((w2.T * M_p * w2)[0])
    w3 = (M_p * w1).cross(M_p * w2).applyfunc(sp.simplify)
    q3 = sp.simplify((w3.T * M_p * w3)[0])
    assert sp.expand((w1.T * M_p * w2)[0]) == 0
    assert sp.expand((w1.T * M_p * w3)[0]) == 0
    assert sp.expand((w2.T * M_p * w3)[0]) == 0

    lam1, lam2, lam3 = sp.Rational(-3, 5), sp.Rational(4, 5), sp.Rational(3, 5)
    a1, a2, a3 = sp.simplify(lam1 / q1), sp.simplify(lam2 / q2), sp.simplify(lam3 / q3)
    assert all(cert_pos_qsqrt(val, 5) for val in (a1, a2, a3))
    H_target = (a1 * w1 * w1.T + a2 * w2 * w2.T + a3 * w3 * w3.T).applyfunc(sp.expand)

    d_exact = [
        sp.Rational(453, 760) - sp.Rational(13, 760) * sp.sqrt(5),
        sp.Rational(197, 836) + sp.Rational(157, 836) * sp.sqrt(5),
        sp.Rational(-303, 760) + sp.Rational(207, 760) * sp.sqrt(5),
        sp.Rational(3, 38) - sp.Rational(3, 380) * sp.sqrt(5),
        sp.Rational(502, 1045) - sp.Rational(843, 4180) * sp.sqrt(5),
        sp.Rational(367, 2090) - sp.Rational(233, 4180) * sp.sqrt(5),
        sp.Rational(1, 20),
        sp.Rational(1, 20),
        sp.Rational(1, 20),
    ]
    assert all(cert_pos_qsqrt(di, 5) for di in d_exact)
    D_mat = sp.diag(*d_exact)
    assert (U_p.T * D_mat * U_p - H_target).applyfunc(sp.expand) == sp.zeros(3)

    W_eig = (U_p * M_p * sp.Matrix.hstack(w1, w2, w3)).applyfunc(sp.expand)
    N1 = sp.diag(sp.expand(a1 * q1**2), sp.expand(a2 * q2**2), sp.expand(a3 * q3**2))
    assert all(cert_pos_qsqrt(N1[k, k], 5) for k in range(3))
    assert (W_eig.T * D_mat * W_eig - N1).applyfunc(sp.expand) == sp.zeros(3)

    Lam_p = sp.diag(lam1, lam2, lam3)
    Sq_p = sp.diag(sp.Rational(4, 5), sp.Rational(3, 5), sp.Rational(4, 5))
    assert Lam_p**2 + Sq_p**2 == sp.eye(3)

    A_raw = (U_p * M_p * U_p.T).applyfunc(sp.expand)
    assert A_raw == A_raw.T
    N1_inv_Lam = sp.diag(*[sp.simplify(Lam_p[k, k] / N1[k, k]) for k in range(3)])
    assert (A_raw - W_eig * N1_inv_Lam * W_eig.T).applyfunc(sp.expand) == sp.zeros(9)

    P_p = [[0 if A_raw[i, j] == 0 else 1 for j in range(9)] for i in range(9)]
    assert all(P_p[i][j] == P_p[j][i] for i in range(9) for j in range(9))
    zeros_p = sum(1 - P_p[i][j] for i in range(9) for j in range(9))
    assert zeros_p == 28

    inv_d = [sp.simplify(1 / di) for di in d_exact]

    def ip_invd(x, y):
        return sp.expand(sum(inv_d[i] * x[i] * y[i] for i in range(9)))

    ns_p = U_p.T.nullspace()
    assert len(ns_p) == 6
    orth_p = []
    nrms_p = []
    for v in ns_p:
        wv = v.applyfunc(sp.expand)
        for ov, nrm2 in zip(orth_p, nrms_p):
            coeff = sp.simplify(ip_invd(ov, wv) / nrm2)
            wv = (wv - coeff * ov).applyfunc(sp.expand)
        nrm2 = ip_invd(wv, wv)
        assert cert_pos_qsqrt(nrm2, 5)
        orth_p.append(wv)
        nrms_p.append(nrm2)

    V2 = sp.Matrix.hstack(*orth_p)
    N2 = sp.diag(*nrms_p)
    D_inv = sp.diag(*inv_d)
    assert (V2.T * D_inv * V2 - N2).applyfunc(sp.expand) == sp.zeros(6)
    assert (W_eig.T * V2).applyfunc(sp.expand) == sp.zeros(3, 6)
    N1_inv = sp.diag(*[sp.simplify(1 / N1[k, k]) for k in range(3)])
    N2_inv = sp.diag(*[sp.simplify(1 / N2[k, k]) for k in range(6)])
    assert (D_mat * W_eig * N1_inv * W_eig.T * D_mat + V2 * N2_inv * V2.T - D_mat).applyfunc(sp.expand) == sp.zeros(9)

    K1_p = sp.Matrix([
        [0, 1, 2, -1, 1, 2],
        [-1, 0, 1, 2, -1, 1],
        [-2, -1, 0, 1, 2, -1],
        [1, -2, -1, 0, 1, 2],
        [-1, 1, -2, -1, 0, 1],
        [-2, -1, 1, -2, -1, 0],
    ]) * sp.Rational(1, 3)
    Q1_p = cayley(K1_p)
    Q2_p = cayley(sp.Matrix([[0, 1, 3], [-1, 0, 2], [-3, -2, 0]]) * sp.Rational(1, 2))

    D_p = (-Q2_p.T * Lam_p * Q2_p).applyfunc(sp.simplify)
    assert D_p == D_p.T
    min_D_p = min(abs(frac_from_sympy(D_p[i, j])) for i in range(3) for j in range(3))
    assert min_D_p == Fraction(4, 405)

    sqrt_d_ivs = [ival_sqrt(eval_qsqrt_d(di, 5, sqrt5_iv), 35) for di in d_exact]
    inv_sqrt_d_ivs = [iv.inv() for iv in sqrt_d_ivs]
    inv_sqrt_n1_ivs = [ival_sqrt(eval_qsqrt_d(N1[k, k], 5, sqrt5_iv), 35).inv() for k in range(3)]
    inv_sqrt_n2_ivs = [ival_sqrt(eval_qsqrt_d(nrms_p[k], 5, sqrt5_iv), 35).inv() for k in range(6)]
    sq_p_ivs = [IVal(Fraction(4, 5)), IVal(Fraction(3, 5)), IVal(Fraction(4, 5))]

    min_B1_lb = None
    for i in range(9):
        for j in range(6):
            acc = IVal(Fraction(0, 1))
            for k in range(6):
                val_iv = eval_qsqrt_d(V2[i, k], 5, sqrt5_iv)
                acc = acc + val_iv * inv_sqrt_n2_ivs[k] * IVal(frac_from_sympy(Q1_p[k, j]))
            entry_iv = inv_sqrt_d_ivs[i] * acc
            lb = entry_iv.abs_lower()
            assert lb > 0, f"B1_p[{i},{j}] not certified nonzero"
            if min_B1_lb is None or lb < min_B1_lb:
                min_B1_lb = lb

    min_B2_lb = None
    for i in range(9):
        for j in range(3):
            acc = IVal(Fraction(0, 1))
            for k in range(3):
                val_iv = eval_qsqrt_d(W_eig[i, k], 5, sqrt5_iv)
                acc = acc + val_iv * inv_sqrt_n1_ivs[k] * sq_p_ivs[k] * IVal(frac_from_sympy(Q2_p[k, j]))
            entry_iv = sqrt_d_ivs[i] * acc
            lb = entry_iv.abs_lower()
            assert lb > 0, f"B2_p[{i},{j}] not certified nonzero"
            if min_B2_lb is None or lb < min_B2_lb:
                min_B2_lb = lb

    fi_p = {}
    for k in range(5):
        Zk = build_Z_pattern(P_p, 3, k)
        ok = is_fully_indecomposable(Zk)
        assert ok
        fi_p[18 + k] = ok

    K3_4 = sp.Matrix([
        [0, 1, 2, -2],
        [-1, 0, 3, 1],
        [-2, -3, 0, 2],
        [2, -1, -2, 0],
    ]) * sp.Rational(1, 3)
    Q3_4 = cayley(K3_4)

    min_B2_19_lb = None
    for i in range(9):
        for j in range(4):
            acc = IVal(Fraction(0, 1))
            for k in range(3):
                val_iv = eval_qsqrt_d(W_eig[i, k], 5, sqrt5_iv)
                acc = acc + val_iv * inv_sqrt_n1_ivs[k] * sq_p_ivs[k] * IVal(frac_from_sympy(Q3_4[k, j]))
            entry_iv = sqrt_d_ivs[i] * acc
            lb = entry_iv.abs_lower()
            assert lb > 0
            if min_B2_19_lb is None or lb < min_B2_19_lb:
                min_B2_19_lb = lb

    ext19_cert = {}
    for sign in (1, -1):
        Delta4 = sp.diag(sp.Rational(3, 5), sp.Rational(-4, 5), sp.Rational(-3, 5), sp.Integer(sign))
        D4 = (Q3_4.T * Delta4 * Q3_4).applyfunc(sp.simplify)
        min_D19_exact = min(abs(frac_from_sympy(D4[i, j])) for i in range(4) for j in range(4))
        assert min_D19_exact > 0
        ext19_cert[str(sign)] = {
            "min_B1_lb": floor_decimal_str(min_B1_lb, 12),
            "min_B2_lb": floor_decimal_str(min_B2_19_lb, 12),
            "min_D_exact": str(min_D19_exact),
            "min_D_lb": floor_decimal_str(min_D19_exact, 12),
        }

    return {
        "n": 18,
        "P_perles_zeros": zeros_p,
        "Z_18_zeros": sum(1 - build_Z_pattern(P_p, 3, 0)[i][j] for i in range(18) for j in range(18)),
        "Z_19_zeros": sum(1 - build_Z_pattern(P_p, 3, 1)[i][j] for i in range(19) for j in range(19)),
        "min_B1_lb": floor_decimal_str(min_B1_lb, 12),
        "min_B2_lb": floor_decimal_str(min_B2_lb, 12),
        "min_D_exact": str(min_D_p),
        "min_D_lb": floor_decimal_str(min_D_p, 12),
        "fully_indecomposable_n": fi_p,
        "ext_n19": ext19_cert,
    }


# ---------------------------------------------------------------------------
# 6. Verify Open Problem 5.4 Reduction on Non-Fano (7_3^-) Realizable Matroid
# ---------------------------------------------------------------------------

def verify_nonfano_reduction():
    pts = [
        sp.Matrix([1, 0, 0]),
        sp.Matrix([0, 1, 0]),
        sp.Matrix([0, 0, 1]),
        sp.Matrix([1, 1, 0]),
        sp.Matrix([1, 0, 1]),
        sp.Matrix([0, 1, 1]),
        sp.Matrix([1, 1, 1]),
    ]
    flats = []
    for i in range(7):
        for j in range(i + 1, 7):
            nv = pts[i].cross(pts[j])
            fl = tuple(k for k in range(7) if nv.dot(pts[k]) == 0)
            if fl not in [f[0] for f in flats]:
                flats.append((fl, nv))
    assert len(flats) == 9
    for drop in range(7):
        M6 = sp.Matrix([pts[k].T for k in range(7) if k != drop])
        assert M6.rank() == 3
    P_nf = [[0 if pts[i].dot(flats[j][1]) == 0 else 1 for j in range(9)] for i in range(7)]
    Z_nf = build_Z_pattern(P_nf, 3, 0)
    assert len(Z_nf) == 16 and is_fully_indecomposable(Z_nf)
    return {"m1": 7, "m2": 9, "n": 16, "fully_indecomposable": True}


def main():
    here = os.path.abspath(__file__)
    ast_res = ast_audit_self(here)
    assert ast_res == (0, 0, 0), f"AST audit failed: {ast_res}"

    obs = verify_algebraic_obstructions()
    ml = verify_maclane_x16()
    pr = verify_perles_y18()
    nf = verify_nonfano_reduction()

    summary = {
        "AST_AUDIT": ast_res,
        "obstructions": obs,
        "maclane_X16": ml,
        "perles_Y18": pr,
        "nonfano_reduction": nf,
        "STATUS": "ZERO_FLOAT_ALL_PASS",
    }
    print(json.dumps(summary, indent=2))
    out_path = os.path.join(os.path.dirname(here), "zero_float_report.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
