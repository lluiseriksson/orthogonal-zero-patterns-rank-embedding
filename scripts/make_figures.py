"""
Generate publication-grade 300-DPI figures (PDF + PNG) using exact symbolic / 60-digit
mpmath arithmetic for:
  "Disproof of the Djokovic-Severini-Szollosi Zero-Pattern Conjectures and
   ETR-Completeness of Orthogonal Support Realizability"
"""

import os
import sys
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.colors import ListedColormap

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import sympy as sp  # noqa: E402
import verify_zero_float as vzf  # noqa: E402
import hp_check as hpc  # noqa: E402

mp.mp.dps = 60


def get_maclane_and_perles_patterns():
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    U_ml = sp.Matrix([
        [0, 1, -w], [0, 1, -w**2], [1, 0, -1], [1, 0, -w],
        [1, 0, -w**2], [1, -1, 0], [1, -w, 0], [1, -w**2, 0],
    ]).applyfunc(sp.expand)
    M_ml = sp.Matrix([[1, 1, 1], [1, 1, -2], [1, -2, 1]])
    A_ml = (sp.Rational(1, 24) * U_ml * M_ml * U_ml.H).applyfunc(sp.expand)
    P_ml = [[0 if A_ml[i, j] == 0 else 1 for j in range(8)] for i in range(8)]
    Z16 = vzf.build_Z_pattern(P_ml, 3, 0)

    phi = (1 + sp.sqrt(5)) / 2
    U_p = sp.Matrix([
        [0, 0, 1], [1, 0, 1], [phi, 1, 1], [1, phi, 1], [0, 1, 1],
        [1, -1, 0], [phi, 1, 0], [0, 1, 0], [1, 0, 0],
    ])
    M_p = sp.Matrix([[phi - 1, 0, 0], [0, 1, -1], [0, -1, 0]])
    A_p = (U_p * M_p * U_p.T).applyfunc(sp.expand)
    P_p = [[0 if A_p[i, j] == 0 else 1 for j in range(9)] for i in range(9)]
    Z18 = vzf.build_Z_pattern(P_p, 3, 0)
    return P_ml, Z16, P_p, Z18


def plot_fig1(Z16, Z18, out_dir):
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.labelsize": 9,
    })
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 4.3), dpi=300)

    specs = [
        (axes[0], Z16, 8, 5, 3, r"(a) MacLane $8_3$ Pattern $\mathcal{Z}(P_{\mathrm{ML}}, 3, 0)$ ($16\times 16$, 79 zeros)"),
        (axes[1], Z18, 9, 6, 3, r"(b) Perles (9,9) Pattern $\mathcal{Z}(P_{\mathrm{Perles}}, 3, 0)$ ($18\times 18$, 100 zeros)"),
    ]

    for ax, Z, m, mr, r, title in specs:
        n = len(Z)
        img = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i < m and j < m:
                    img[i][j] = 1 if Z[i][j] == 1 else 0
                elif Z[i][j] == 1:
                    img[i][j] = 2
                else:
                    img[i][j] = 3

        cmap = ListedColormap(["#edf2f7", "#1a365d", "#4a7c9b", "#f6c6c6"])
        ax.imshow(img, cmap=cmap, vmin=0, vmax=3, interpolation="nearest")

        for k in range(n + 1):
            ax.axhline(k - 0.5, color="#ffffff", lw=0.45)
            ax.axvline(k - 0.5, color="#ffffff", lw=0.45)

        for cut in (m - 0.5, m + mr - 0.5):
            ax.axhline(cut, color="#111111", lw=1.4)
            ax.axvline(cut, color="#111111", lw=1.4)

        rect = patches.Rectangle(
            (m - 0.5, m - 0.5), m, mr,
            linewidth=1.6, edgecolor="#c53030", facecolor="none", linestyle="--"
        )
        ax.add_patch(rect)
        ax.text(
            m + m / 2.0 - 0.5, m + mr / 2.0 - 0.5,
            rf"$0_{{{mr}\times {m}}}$" + "\n(rank $\\leq 3$)",
            ha="center", va="center", fontsize=8.3, fontweight="bold", color="#9b2c2c",
            bbox=dict(boxstyle="round,pad=0.22", fc="#f6c6c6", ec="none", alpha=0.92),
        )
        ax.text(
            m / 2.0 - 0.5, m / 2.0 - 0.5, r"$P$", ha="center", va="center",
            fontsize=11, fontweight="bold", color="#ffffff",
            bbox=dict(boxstyle="round,pad=0.2", fc="#1a365d", ec="none", alpha=0.85),
        )

        ax.set_title(title, pad=8)
        ax.set_xticks([m / 2.0 - 0.5, m + mr / 2.0 - 0.5, m + mr + r / 2.0 - 0.5])
        ax.set_xticklabels([rf"$C_1$ ({m})", rf"$C_2$ ({mr})", rf"$C_3$ ({r})"])
        ax.set_yticks([m / 2.0 - 0.5, m + mr / 2.0 - 0.5, m + mr + r / 2.0 - 0.5])
        ax.set_yticklabels([rf"$R_1$ ({m})", rf"$R_2$ ({mr})", rf"$R_3$ ({r})"])
        ax.tick_params(length=0)

    legend_handles = [
        patches.Patch(facecolor="#1a365d", edgecolor="#333333", label="Nonzero in $A$ ($P_{ij}=1$)"),
        patches.Patch(facecolor="#edf2f7", edgecolor="#333333", label="Zero in $A$ ($P_{ij}=0$)"),
        patches.Patch(facecolor="#4a7c9b", edgecolor="#333333", label="Certified nonzero auxiliary block"),
        patches.Patch(facecolor="#f6c6c6", edgecolor="#c53030", linestyle="--", label="Zero block forcing rank $\\leq 3$"),
    ]
    fig.legend(
        handles=legend_handles, loc="lower center", ncol=4,
        frameon=False, fontsize=8.2, bbox_to_anchor=(0.5, -0.01)
    )
    fig.tight_layout(rect=[0, 0.06, 1, 1])
    fig.savefig(os.path.join(out_dir, "fig1_zero_patterns.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(out_dir, "fig1_zero_patterns.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


def plot_fig2(out_dir):
    ml_rep = hpc.verify_maclane_hp()
    pr_rep = hpc.verify_perles_hp()

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.labelsize": 9,
    })
    fig, ax = plt.subplots(figsize=(7.6, 3.6), dpi=300)

    labels = [
        r"$X_{16}$: $B_1$ (40)",
        r"$X_{16}$: $B_2$ (24)",
        r"$X_{16}$: $D$ (9)",
        r"$Y_{18}$: $B_1$ (54)",
        r"$Y_{18}$: $B_2$ (27)",
        r"$Y_{18}$: $D$ (9)",
    ]
    vals = [
        mp.mpf(ml_rep["min_B1"]),
        mp.mpf(ml_rep["min_B2"]),
        mp.mpf(ml_rep["min_D"]),
        mp.mpf(pr_rep["min_B1"]),
        mp.mpf(pr_rep["min_B2"]),
        mp.mpf(pr_rep["min_D"]),
    ]
    y_vals = [float(mp.log10(v)) for v in vals]
    colors = ["#1a365d", "#2b6cb0", "#4299e1", "#744210", "#b7791f", "#d69e2e"]

    x = list(range(len(labels)))
    bars = ax.bar(
        x, [y + 4.0 for y in y_vals], bottom=-4.0,
        color=colors, edgecolor="#222222", linewidth=0.7, width=0.58
    )
    ax.axhline(-3.0, color="#718096", linestyle=":", linewidth=1.0, label=r"Margin threshold $10^{-3}$")
    ax.set_ylim(-4.0, 0.0)
    ax.set_xticks(x)
    ax.set_xticklabels(labels, rotation=15, ha="right")
    ax.set_ylabel(r"$\log_{10}\!\left(\min_{i,j}|M_{ij}|\right)$")
    ax.set_title(r"Certified Minimum Nonzero Entry Magnitudes in Auxiliary Blocks (60-digit mpmath; zeros $< 10^{-61}$)")

    for bar, v, yv in zip(bars, vals, y_vals):
        ax.text(
            bar.get_x() + bar.get_width() / 2.0, yv + 0.08,
            f"{mp.nstr(v, 4)}", ha="center", va="bottom", fontsize=8
        )

    ax.grid(axis="y", linestyle="--", alpha=0.35)
    ax.legend(loc="upper right", frameon=True, fontsize=8.2)
    fig.tight_layout()
    fig.savefig(os.path.join(out_dir, "fig2_entry_magnitudes.pdf"), bbox_inches="tight")
    fig.savefig(os.path.join(out_dir, "fig2_entry_magnitudes.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


def main():
    out_dir = os.path.join(REPO_ROOT, "paper", "figs")
    os.makedirs(out_dir, exist_ok=True)
    _, Z16, _, Z18 = get_maclane_and_perles_patterns()
    plot_fig1(Z16, Z18, out_dir)
    plot_fig2(out_dir)
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
