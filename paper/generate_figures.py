#!/usr/bin/env python3
"""
Generate publication-grade vector figures for the KS31 & I_3322 companion paper.
Reads directly from verified JSON artifacts in ks31_gpu/results/ and i3322_hunt/.
Outputs both .pdf (for LaTeX/arXiv) and .svg (for Typst) in paper/figures/.
"""

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 8.2,
    "axes.titlesize": 9.2,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.3,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 7.6,
    "legend.fontsize": 7.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "svg.fonttype": "path",
})

NAVY = "#1B365D"
TEAL = "#008080"
CORAL = "#D95F02"
PURPLE = "#6A3D9A"
SLATE = "#5C6B73"
SOFT_BLUE = "#DCEAF7"
SOFT_ORANGE = "#FDE8D7"
SOFT_PURPLE = "#ECE2F8"
GREEN = "#2E7D32"


def make_fig1():
    """Fig 1: Cross-Product Propagation DAG Collapse + 1-Seed Complex-to-Real Collapse schematic."""
    gate0 = json.loads((ROOT / "ks31_gpu" / "results" / "gate0_results.json").read_text())["benchmarks"]

    fig = plt.figure(figsize=(7.4, 3.25), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[0.95, 1.32], wspace=0.18)

    # --- Panel A: DOF Collapse ---
    ax = fig.add_subplot(gs[0])
    labels = ["CK31\n($\\mathbb{R}^3$)", "Schütte 33\n($\\mathbb{R}^3$)", "Peres 33\n($\\mathbb{R}^3$)", "Penrose 33\n($\\mathbb{C}^3$)"]
    keys = ["CK31", "Schuette33", "Peres33", "Penrose33_C3"]
    raw_dof = [62, 66, 66, 66]
    eff_dof = [gate0[k]["d_eff"] for k in keys]
    times = [gate0[k]["total_time_s"] for k in keys]
    seeds = [gate0[k]["num_seeds"] for k in keys]

    x = np.arange(len(labels))
    w = 0.34
    bars_raw = ax.bar(x - w / 2, raw_dof, width=w, color="#B8C4D0", edgecolor=NAVY, linewidth=0.7,
                      label="Naive ray DOF ($2n$)")
    bar_colors = [NAVY, TEAL, NAVY, PURPLE]
    bars_eff = ax.bar(x + w / 2, eff_dof, width=w, color=bar_colors, edgecolor="#111111", linewidth=0.7,
                      label="DAG-collapsed $d_{\\mathrm{eff}}$")

    ax.set_yscale("log")
    ax.set_ylim(1, 320)
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=7.4)
    ax.set_ylabel("Degrees of Freedom (log scale)")
    ax.set_title("(a) Cross-Product DAG DOF Collapse", pad=8, loc="left")
    ax.grid(axis="y", linestyle=":", alpha=0.45, linewidth=0.6)
    ax.set_axisbelow(True)

    for i, (br, be) in enumerate(zip(bars_raw, bars_eff)):
        ax.text(br.get_x() + br.get_width() / 2, raw_dof[i] * 1.12, f"{raw_dof[i]}",
                ha="center", va="bottom", fontsize=7.4, color=SLATE, fontweight="bold")
        ax.text(be.get_x() + be.get_width() / 2, eff_dof[i] * 1.16,
                f"{eff_dof[i]}\n({times[i]:.2f}s)",
                ha="center", va="bottom", fontsize=6.9, color=bar_colors[i], fontweight="bold",
                linespacing=1.05)

    for i, s in enumerate(seeds):
        badge_col = SOFT_BLUE if s == 1 else SOFT_PURPLE
        txt_col = NAVY if s == 1 else PURPLE
        ax.text(x[i], 1.15, f"seeds={s}", ha="center", va="bottom", fontsize=6.3,
                color=txt_col, fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.16", facecolor=badge_col, edgecolor=txt_col, lw=0.5))

    ax.legend(loc="upper center", ncol=1, frameon=True, facecolor="white", framealpha=0.95,
              edgecolor="#CCCCCC", fontsize=6.8)

    # --- Panel B: 1-Seed Complex-to-Real Collapse Theorem Schematic ---
    ax2 = fig.add_subplot(gs[1])
    ax2.set_xlim(0, 10.6)
    ax2.set_ylim(0, 10.0)
    ax2.axis("off")
    ax2.set_title("(b) 1-Seed Complex-to-Real Collapse Theorem", pad=8, loc="left")

    # Top box: num_seeds <= 1 -> Collapse to R^3
    top_bg = FancyBboxPatch((0.12, 5.25), 10.36, 4.45, boxstyle="round,pad=0.15,rounding_size=0.28",
                            facecolor="#F4F8FC", edgecolor=NAVY, linewidth=1.0)
    ax2.add_patch(top_bg)
    ax2.text(5.30, 9.25, "Case 1: 1-Seed DAG ($\\mathrm{seeds} \\leq 1$) $\\Rightarrow$ Collapses to $\\mathbb{R}^3$",
             fontsize=7.6, fontweight="bold", color=NAVY, ha="center", va="center")

    b1 = FancyBboxPatch((0.35, 6.25), 2.95, 2.35, boxstyle="round,pad=0.10,rounding_size=0.18",
                        facecolor="white", edgecolor=NAVY, linewidth=0.8)
    b2 = FancyBboxPatch((3.82, 6.25), 3.05, 2.35, boxstyle="round,pad=0.10,rounding_size=0.18",
                        facecolor=SOFT_BLUE, edgecolor=NAVY, linewidth=0.8)
    b3 = FancyBboxPatch((7.38, 6.25), 2.88, 2.35, boxstyle="round,pad=0.10,rounding_size=0.18",
                        facecolor="#E8F5E9", edgecolor=GREEN, linewidth=0.9)
    for b in (b1, b2, b3):
        ax2.add_patch(b)

    ax2.text(1.82, 8.05, "Frame + 1 Seed", ha="center", va="center", fontsize=7.0, fontweight="bold", color=NAVY)
    ax2.text(1.82, 7.25, "$\\{t_0,t_1,t_2\\},\\; s \\in \\mathbb{C}^3$", ha="center", va="center", fontsize=6.7, color="#222")
    ax2.text(1.82, 6.62, "$W \\in U(3)$ aligns triad", ha="center", va="center", fontsize=6.2, color=SLATE)

    ax2.text(5.34, 8.05, "Diagonal Gauge", ha="center", va="center", fontsize=7.0, fontweight="bold", color=NAVY)
    ax2.text(5.34, 7.25, "$U = \\mathrm{diag}(e^{i\\phi_k})$", ha="center", va="center", fontsize=6.7, color="#222")
    ax2.text(5.34, 6.62, "$U W s \\in \\mathbb{R}_{\\geq 0}^3$", ha="center", va="center", fontsize=6.5, color=NAVY)

    ax2.text(8.82, 8.05, "Purely Real $\\mathbb{R}^3$", ha="center", va="center", fontsize=7.0, fontweight="bold", color=GREEN)
    ax2.text(8.82, 7.25, "$\\overline{u \\times v} \\in \\mathbb{R}^3$", ha="center", va="center", fontsize=6.9, color="#222")
    ax2.text(8.82, 6.62, "All rays real!", ha="center", va="center", fontsize=6.4, color=GREEN, fontweight="bold")

    ax2.annotate("", xy=(3.76, 7.42), xytext=(3.36, 7.42),
                 arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=1.1))
    ax2.annotate("", xy=(7.32, 7.42), xytext=(6.93, 7.42),
                 arrowprops=dict(arrowstyle="-|>", color=GREEN, lw=1.1))

    ax2.text(5.30, 5.65, "Lean 4: one_seed_complex_dag_realizable_in_R3  (0 sorry, 0 custom axioms)",
             ha="center", va="center", fontsize=6.0, color=NAVY, style="italic")

    # Bottom box: num_seeds >= 2 -> Genuine Complex Escape
    bot_bg = FancyBboxPatch((0.12, 0.25), 10.36, 4.45, boxstyle="round,pad=0.15,rounding_size=0.28",
                            facecolor="#FAF5FC", edgecolor=PURPLE, linewidth=1.0)
    ax2.add_patch(bot_bg)
    ax2.text(5.30, 4.25, "Case 2: Multi-Seed DAG ($\\mathrm{seeds} \\geq 2$) $\\Rightarrow$ Can Escape $\\mathbb{R}^3$",
             fontsize=7.6, fontweight="bold", color=PURPLE, ha="center", va="center")

    c1 = FancyBboxPatch((0.35, 1.25), 2.95, 2.35, boxstyle="round,pad=0.10,rounding_size=0.18",
                        facecolor="white", edgecolor=PURPLE, linewidth=0.8)
    c2 = FancyBboxPatch((3.82, 1.25), 3.05, 2.35, boxstyle="round,pad=0.10,rounding_size=0.18",
                        facecolor=SOFT_PURPLE, edgecolor=PURPLE, linewidth=0.8)
    c3 = FancyBboxPatch((7.38, 1.25), 2.88, 2.35, boxstyle="round,pad=0.10,rounding_size=0.18",
                        facecolor=SOFT_ORANGE, edgecolor=CORAL, linewidth=0.9)
    for b in (c1, c2, c3):
        ax2.add_patch(b)

    ax2.text(1.82, 3.05, "$\\geq 2$ Free Seeds", ha="center", va="center", fontsize=7.0, fontweight="bold", color=PURPLE)
    ax2.text(1.82, 2.25, "$s_1$ realified by $U$", ha="center", va="center", fontsize=6.5, color="#222")
    ax2.text(1.82, 1.62, "$s_2$ keeps phases", ha="center", va="center", fontsize=6.4, color=PURPLE)

    ax2.text(5.34, 3.05, "Bargmann Phase", ha="center", va="center", fontsize=7.0, fontweight="bold", color=PURPLE)
    ax2.text(5.34, 2.25, "$\\mathrm{Im}\\,\\Delta_3(u,v,w) \\neq 0$", ha="center", va="center", fontsize=6.6, color="#222")
    ax2.text(5.34, 1.62, "Penrose 33: $-i\\sqrt{2}$", ha="center", va="center", fontsize=6.4, color=PURPLE)

    ax2.text(8.82, 3.05, "Wave 2 Filter", ha="center", va="center", fontsize=7.0, fontweight="bold", color=CORAL)
    ax2.text(8.82, 2.25, "Must enforce", ha="center", va="center", fontsize=6.5, color="#222")
    ax2.text(8.82, 1.62, "num_seeds $\\geq 2$", ha="center", va="center", fontsize=6.6, color=CORAL, fontweight="bold")

    ax2.annotate("", xy=(3.76, 2.42), xytext=(3.36, 2.42),
                 arrowprops=dict(arrowstyle="-|>", color=PURPLE, lw=1.1))
    ax2.annotate("", xy=(7.32, 2.42), xytext=(6.93, 2.42),
                 arrowprops=dict(arrowstyle="-|>", color=CORAL, lw=1.1))

    ax2.text(5.30, 0.65, "Corollary: complex_escaping_R3_requires_two_seeds  (IsEmpty (OneSeedDAG G))",
             ha="center", va="center", fontsize=6.0, color=PURPLE, style="italic")

    fig.subplots_adjust(left=0.08, right=0.99, top=0.90, bottom=0.14)
    for ext in ("pdf", "svg"):
        fig.savefig(FIG_DIR / f"fig1_dag_collapse_and_complex_theorem.{ext}", bbox_inches="tight")
    plt.close(fig)
    print("Generated fig1_dag_collapse_and_complex_theorem.{pdf,svg}")


def make_fig2():
    """Fig 2: Exact I_3322 quantum value curve across d=2..12 with zoomed crossing inset."""
    data = json.loads((ROOT / "i3322_hunt" / "i3322_sweep_results.json").read_text())["sweep"]
    dims = list(range(2, 13))
    chain_vals = [data[str(d)]["chain_opt"] for d in dims]
    overall = [data[str(d)]["overall_max"] for d in dims]

    fig = plt.figure(figsize=(7.4, 3.25), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.15, 1.0], wspace=0.28)

    # --- Panel A: Full d=2..12 Brickwork Chain Ascent vs 1/4 Ceiling ---
    ax = fig.add_subplot(gs[0])
    ax.axvspan(1.7, 4.4, color=SOFT_BLUE, alpha=0.55, zorder=0)
    ax.text(1.85, 0.2545, "Falconi (2026): $\\beta_{2..4}=\\frac{1}{4}$; open chains $\\leq \\frac{1}{4}-10^{-4}$ ($d\\leq 11$)",
            ha="left", va="center", fontsize=6.1, color=NAVY, fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=NAVY, alpha=0.94, lw=0.6))

    ax.axhline(0.25, color="#333333", linestyle="--", linewidth=1.0, zorder=1, label="Qubit ceiling $1/4 = 0.25$")
    ax.plot(dims, overall, "s-", color=SLATE, markersize=4.3, linewidth=1.2, alpha=0.85,
            label="Unconstrained GPU seesaw ($\\mathbb{R}^d, \\mathbb{C}^d$)", zorder=3)
    ax.plot(dims, chain_vals, "o-", color=CORAL, markersize=5.0, linewidth=1.8,
            label="1D brickwork chain optimum", zorder=4)

    ax.scatter([12], [chain_vals[-1]], s=68, color=GREEN, edgecolor="black", linewidth=0.9, zorder=6)
    ax.annotate("d = 12 crossing\n0.25006437",
                xy=(12, chain_vals[-1]), xytext=(8.1, 0.2315),
                fontsize=7.0, fontweight="bold", color=GREEN,
                arrowprops=dict(arrowstyle="-|>", color=GREEN, lw=1.1, connectionstyle="arc3,rad=-0.18"),
                bbox=dict(boxstyle="round,pad=0.22", facecolor="#E8F5E9", edgecolor=GREEN, lw=0.7))

    ax.annotate("0.2071", xy=(2, chain_vals[0]), xytext=(2.5, 0.2062), fontsize=6.9, color=CORAL, fontweight="bold")
    ax.annotate("0.249855", xy=(11, chain_vals[-2]), xytext=(7.8, 0.2435), fontsize=6.9, color=CORAL,
                arrowprops=dict(arrowstyle="->", color=CORAL, lw=0.8))

    ax.set_xlim(1.6, 12.5)
    ax.set_ylim(0.201, 0.2585)
    ax.set_xticks(dims)
    ax.set_xlabel("Local Hilbert-Space Dimension $d$")
    ax.set_ylabel("Quantum Value $I_{3322}$")
    ax.set_title("(a) Dimension Sweep Across $d = 2 \\dots 12$", pad=8, loc="left")
    ax.grid(True, linestyle=":", alpha=0.45, linewidth=0.6)
    ax.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#CCCCCC",
              fontsize=6.5)

    # --- Panel B: Zoomed Margin (Value - 1/4) x 10^4 for d=8..12 ---
    ax2 = fig.add_subplot(gs[1])
    z_dims = list(range(8, 13))
    z_chain = [(data[str(d)]["chain_opt"] - 0.25) * 1e4 for d in z_dims]
    z_cplx = [(data[str(d)]["complex_seesaw"] - 0.25) * 1e4 for d in z_dims]
    z_real = [(data[str(d)]["real_seesaw"] - 0.25) * 1e4 for d in z_dims]

    ax2.axhline(0.0, color="#333333", linestyle="--", linewidth=1.0, zorder=1)
    ax2.axhspan(0.0, 2.5, color="#E8F5E9", alpha=0.48, zorder=0)
    ax2.text(7.9, 1.95, "Strictly beats $1/4$ ($\\Delta > 0$)", fontsize=6.9, color=GREEN, fontweight="bold")

    ax2.plot(z_dims, z_real, "^--", color=NAVY, markersize=4.6, linewidth=1.1, alpha=0.85,
             label="Real seesaw max", zorder=3)
    ax2.plot(z_dims, z_cplx, "D-", color=PURPLE, markersize=4.4, linewidth=1.3, alpha=0.9,
             label="Complex seesaw max", zorder=4)
    ax2.plot(z_dims, z_chain, "o-", color=CORAL, markersize=5.2, linewidth=1.8,
             label="Brickwork chain opt", zorder=5)

    lean_cert_margin = 0.635
    ax2.scatter([12], [lean_cert_margin], marker="*", s=115, color=GREEN, edgecolor="black",
                linewidth=0.6, zorder=7, label="Lean 4 cert ($> +0.635\\times 10^{-4}$)")

    ax2.annotate("+0.6437", xy=(12, z_chain[-1]), xytext=(10.35, 1.25),
                 fontsize=7.0, fontweight="bold", color=CORAL,
                 arrowprops=dict(arrowstyle="-|>", color=CORAL, lw=0.9))
    ax2.annotate("Lean 4 rational\n> +0.6350", xy=(12, lean_cert_margin), xytext=(8.0, -3.5),
                 fontsize=6.8, fontweight="bold", color=GREEN,
                 arrowprops=dict(arrowstyle="-|>", color=GREEN, lw=0.9, connectionstyle="arc3,rad=-0.12"),
                 bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=GREEN, lw=0.7))
    ax2.annotate("-1.4525", xy=(11, z_chain[-2]), xytext=(10.5, -5.6),
                 fontsize=6.8, color=CORAL,
                 arrowprops=dict(arrowstyle="->", color=CORAL, lw=0.8))

    ax2.set_xlim(7.7, 12.45)
    ax2.set_ylim(-15.0, 2.5)
    ax2.set_xticks(z_dims)
    ax2.set_xlabel("Local Dimension $d$ (Zoom $d = 8 \\dots 12$)")
    ax2.set_ylabel("Margin $(I_{3322} - 1/4) \\times 10^4$")
    ax2.set_title("(b) Sharp $d = 12$ Crossing & Lean 4 Cert", pad=8, loc="left")
    ax2.grid(True, linestyle=":", alpha=0.45, linewidth=0.6)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.95, edgecolor="#CCCCCC",
               fontsize=6.2)

    fig.subplots_adjust(left=0.09, right=0.99, top=0.90, bottom=0.14)
    for ext in ("pdf", "svg"):
        fig.savefig(FIG_DIR / f"fig2_i3322_dimension_curve.{ext}", bbox_inches="tight")
    plt.close(fig)
    print("Generated fig2_i3322_dimension_curve.{pdf,svg}")


def make_fig3():
    """Fig 3: Stream 1 Non-Z^3-Shadow Lattice MUS Harvest & Streams 2-3 GPU Realizability Gap."""
    s1 = json.loads((ROOT / "ks31_gpu" / "results" / "stream1_lattice_results.json").read_text())["lattices"]
    s23 = json.loads((ROOT / "ks31_gpu" / "results" / "stream2_3_gpu_results.json").read_text())

    fig = plt.figure(figsize=(7.4, 3.15), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.08, 1.12], wspace=0.33)

    # --- Panel A: Stream 1 Non-Z^3-Shadow MUS Sizes ---
    ax = fig.add_subplot(gs[0])
    non_z3_order = [
        ("2_Z_sqrt2", "$\\mathbb{Z}[\\sqrt{2}]$ ($\\mathbb{R}^3$)", "Peres 33"),
        ("6_Z_i_Gaussian_C3", "$\\mathbb{Z}[i]$ ($\\mathbb{C}^3$)", "Penrose 33"),
        ("7_Z_omega_Eisenstein_C3", "$\\mathbb{Z}[\\omega]$ ($\\mathbb{C}^3$)", "Cabello 14t!"),
        ("8a_Z_i_sqrt2_C3", "$\\mathbb{Z}[i,\\sqrt{2}]$ ($\\mathbb{C}^3$)", "Schütte 33"),
        ("8b_Z_i_sqrt3_C3", "$\\mathbb{Z}[i,\\sqrt{3}]$ ($\\mathbb{C}^3$)", "Schütte 33"),
        ("9_Z_sqrt_neg2_C3", "$\\mathbb{Z}[\\sqrt{-2}]$ ($\\mathbb{C}^3$)", "33v/16t"),
        ("3_Z_sqrt3", "$\\mathbb{Z}[\\sqrt{3}]$ ($\\mathbb{R}^3$)", "37v/16t"),
        ("4_Z_phi_icosahedral", "$\\mathbb{Z}[\\phi]$ ($\\mathbb{R}^3$)", "67v/33t"),
        ("5_Z_sqrt5", "$\\mathbb{Z}[\\sqrt{5}]$ ($\\mathbb{R}^3$)", "71v/35t"),
    ]
    y_pos = np.arange(len(non_z3_order))
    sizes = [s1[k]["non_z3_shadow_best_mus_size"] for k, _, _ in non_z3_order]
    colors = [CORAL if "omega" in k else (PURPLE if "C3" in k else NAVY) for k, _, _ in non_z3_order]

    ax.barh(y_pos, sizes, height=0.64, color=colors, edgecolor="#222222", linewidth=0.6, alpha=0.9)
    ax.axvline(31, color=GREEN, linestyle="--", linewidth=1.1, label="CK31 ($n=31$)")
    ax.set_yticks(y_pos)
    ax.set_yticklabels([lbl for _, lbl, _ in non_z3_order], fontsize=7.1)
    ax.invert_yaxis()
    ax.set_xlim(0, 102)
    ax.set_xlabel("Smallest Non-$\\mathbb{Z}^3$-Shadow MUS Size $n$")
    ax.set_title("(a) Stream 1: Lattice MUS Harvest", pad=8, loc="left")
    ax.grid(axis="x", linestyle=":", alpha=0.45, linewidth=0.6)
    ax.set_axisbelow(True)

    for i, (sz, (_, _, note)) in enumerate(zip(sizes, non_z3_order)):
        fw = "bold" if "Cabello" in note else "normal"
        tc = CORAL if "Cabello" in note else "#222222"
        ax.text(sz + 1.6, i, f"{sz} ({note})", va="center", ha="left", fontsize=6.5, color=tc, fontweight=fw)

    ax.legend(loc="center right", bbox_to_anchor=(0.99, 0.56), frameon=True, facecolor="white",
              framealpha=0.94, edgecolor="#CCCCCC", fontsize=6.5)

    # --- Panel B: Streams 2 & 3 Best Continuous Residual max_orth_err (n=19..30) ---
    ax2 = fig.add_subplot(gs[1])
    ns_s3 = [19, 20, 21, 22, 23, 24]
    ns_s2 = [25, 26, 27, 28, 29, 30]
    ns_all = ns_s3 + ns_s2

    r3_err = [s23["stream3_real_R3_control"]["by_n"][str(n)]["best_max_orth_err"] for n in ns_s3] + \
             [s23["stream2_real_R3"]["by_n"][str(n)]["best_max_orth_err"] for n in ns_s2]
    c3_err = [s23["stream3_complex_C3"]["by_n"][str(n)]["best_max_orth_err"] for n in ns_s3] + \
             [s23["stream2_complex_C3"]["by_n"][str(n)]["best_max_orth_err"] for n in ns_s2]

    ax2.axvspan(18.5, 24.5, color=SOFT_PURPLE, alpha=0.45, zorder=0)
    ax2.text(21.45, 0.455, "Stream 3 ($n=19..24$)\nReal-blocked by SkyLadder\n(1-seed graphs: $\\mathbb{C}^3 = \\mathbb{R}^3$)",
             ha="center", va="center", fontsize=6.0, color=PURPLE,
             bbox=dict(boxstyle="round,pad=0.2", facecolor="white", edgecolor=PURPLE, alpha=0.90, lw=0.6))

    ax2.plot(ns_all, r3_err, "o--", color=NAVY, markersize=4.6, linewidth=1.3, label="Best $\\mathbb{R}^3$ search pool")
    ax2.plot(ns_all, c3_err, "s-", color=CORAL, markersize=4.6, linewidth=1.5, label="Best $\\mathbb{C}^3$ search pool")

    ax2.annotate("Unpaired $\\mathbb{C}^3$ pool min\n($n=27$: 0.5783, $d_{\\mathrm{eff}}=2$;\n1-seed $\\Rightarrow \\mathbb{R}^3$ by Thm. 1)",
                 xy=(27, c3_err[8]), xytext=(27.45, 0.445),
                 ha="center", va="center",
                 fontsize=5.8, fontweight="bold", color=CORAL,
                 arrowprops=dict(arrowstyle="-|>", color=CORAL, lw=0.9),
                 bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor=CORAL, alpha=0.92, lw=0.5))

    ax2.set_xlim(18.5, 30.5)
    ax2.set_ylim(0.35, 1.07)
    ax2.set_xticks(ns_all)
    ax2.set_xlabel("Number of Rays $n$ (564 GPU-Screened Graphs)")
    ax2.set_ylabel("Lowest Max Orthogonality Residual")
    ax2.set_title("(b) Streams 2 & 3: Best-Seen Residuals", pad=8, loc="left")
    ax2.grid(True, linestyle=":", alpha=0.45, linewidth=0.6)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.94, edgecolor="#CCCCCC",
               fontsize=6.5)

    fig.subplots_adjust(left=0.14, right=0.99, top=0.90, bottom=0.14)
    for ext in ("pdf", "svg"):
        fig.savefig(FIG_DIR / f"fig3_lattice_and_search_landscape.{ext}", bbox_inches="tight")
    plt.close(fig)
    print("Generated fig3_lattice_and_search_landscape.{pdf,svg}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
