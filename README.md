# Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and ETR-Completeness of Orthogonal Support Realizability

**Author:** Lluis Eriksson

Companion verification suite, exact rational certificates, high-precision checks, adversarial tests, publication figures, and pure-`Init` Lean 4.36.0 formalization resolving Conjectures 1, 2, 3 and Open Problem 5.4 of Djokovic, Severini, and Szollosi (*Electron. J. Linear Algebra* 18, 2009, pp. 649-673; `arXiv:0903.2853`).

## Main Results

1. **Universal Rank-Embedding and Nullity Obstruction (Theorem 3.2):** A unified three-block Halmos dilation pattern `Z(P, r, k)` of order `n = m1 + m2 + k` that forces `rank(A) <= r` on the top-left submatrix of every unitary realization, embeds any non-degenerate rank-`r` matrix (including Hermitian/symmetric matrices with every admissible trace `|t| <= k`, `t = 2m + k (mod 2)`), and is unconditionally fully indecomposable.
2. **Disproof of Conjectures 1 and 3 for all `n >= 16` (Theorem 4.2):** Hermitian polarity of the MacLane `8_3` configuration yields fully indecomposable Hermitian unitary patterns `Z(P_ML, 3, n - 16)` of every admissible trace admitting no orthogonal realization over `R` or any ordered field.
3. **Disproof of Conjecture 2 and Real-Symmetric Conjecture 3 for all `n >= 18` (Theorem 5.2 & Corollary 5.3):** Real symmetric polarity of the Perles `9_3` configuration with exact `Q(sqrt(5))` weights and rational Pythagorean eigenvalues `{-3/5, 4/5, 3/5}` yields fully indecomposable real symmetric orthogonal patterns `Z(P_Perles, 3, n - 18)` admitting no orthogonal realization over `Q` or any subfield `K subset R` with `sqrt(5) not in K`.
4. **ETR-Completeness of Open Problem 5.4 (Theorem 6.2):** Deciding whether a square `(0,1)`-matrix is the zero-pattern of a real orthogonal matrix is `exists R`-complete (and NP-hard), even when restricted to fully indecomposable patterns, via reduction from rank-3 matroid `R`-representability (Kim, de Mesmay, and Miltzow, `arXiv:2301.03221`, 2023).

## Verification Layers

| Layer | File | Verified Scope |
|---|---|---|
| Zero-float exact algebra | `verify/verify_zero_float.py` | AST `(0,0,0)`; symbolic obstructions; exact identities & integer-interval non-vanishing for `X_16`, `X_17^(+/-1)`, `Y_18`, `Y_19^(+/-1)`; Brualdi-Ryser full indecomposability for `n = 16..20` (MacLane) and `n = 18..22` (Perles); Non-Fano `7_3^-` witness (`n = 16`). |
| 60-digit precision | `verify/hp_check.py` | 60-digit `mpmath` unitarity/orthogonality, symmetry, trace, zero residuals (`< 1e-61`), and nonzero margins for `X_16`, `X_17^(+/-1)`, `Y_18`, `Y_19^(+/-1)`. |
| Adversarial unit tests | `tests/test_orthogonal_patterns.py` | 11 `pytest -W error` tests (6 positive + 6 adversarial negative controls). |
| LaTeX parity audit | `verify/check_tex_parity.py` | Parses actual table cells and SHA-256 digests in `paper/main.tex` against reports and LF files on disk. |
| Pure-`Init` Lean 4.36.0 | `lean/OrthogonalZeroPatterns.lean` | 23 audited theorems (`-DwarningAsError=true`, `leanchecker --fresh`, zero `sorry`/`admit`/`native_decide`, standard axioms subset of `{propext, Quot.sound}`, zero `Classical.choice`). |

## Reproduction

```bash
sha256sum --check SHA256SUMS
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error tests/
python verify/check_tex_parity.py
(cd lean && lake build && lake env leanchecker --fresh OrthogonalZeroPatterns && lake env lean AuditAxioms.lean)
```
