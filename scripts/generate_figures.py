#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures for:
  "Exact Entanglement Thresholds for Quantum Channel k-Antidistinguishability:
   The 15-Degree Pauli Gap, T-Magic Landau Z_3 Symmetry Breaking, Conditional
   Min-Entropy Staircases, and Observable-Algebra Leakage Bounds"
"""
from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10.5,
    "axes.titlesize": 11.2,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.linewidth": 0.9,
    "savefig.dpi": 300,
})

OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def bloch_rot(axis: str, theta: float) -> np.ndarray:
    c, s = math.cos(theta), math.sin(theta)
    if axis == "x":
        return np.array([[1.0, 0.0, 0.0], [0.0, c, -s], [0.0, s, c]])
    if axis == "y":
        return np.array([[c, 0.0, s], [0.0, 1.0, 0.0], [-s, 0.0, c]])
    return np.array([[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]])


def fig1_entanglement_gap_and_concurrence() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.55), constrained_layout=True)

    # Panel (a): Exact minimum concurrence C_min(alpha) across the 15-deg gap [45, 60] deg
    deg_gap = np.linspace(45.0, 60.0, 400)
    a_gap = np.radians(deg_gap)
    c2 = np.cos(a_gap) ** 2
    s2 = np.sin(a_gap) ** 2
    C_min = (4.0 * c2 - 1.0) / (2.0 * s2)

    ax1.axvspan(30.0, 45.0, color="#f6d6d6", alpha=0.65, label="Impossible (even with $C = 1$)")
    ax1.fill_between(deg_gap, 0.0, C_min, color="#fce8c5", alpha=0.75, label="Insufficient entanglement ($C < C_{\\min}$)")
    ax1.fill_between(deg_gap, C_min, 1.04, color="#cfe8dc", alpha=0.72, label="Entanglement-assisted feasible")
    ax1.axvspan(60.0, 90.0, color="#d3e3f8", alpha=0.65, label="Unassisted feasible ($C = 0$)")
    ax1.plot(deg_gap, C_min, color="#0d4f8b", lw=2.5, label=r"$C_{\min}(\alpha)$ (exact, Thm. 3.2)")
    ax1.axvline(45.0, color="#9e2a2b", ls="--", lw=1.25)
    ax1.axvline(60.0, color="#1b5e20", ls="--", lw=1.25)
    ax1.scatter([45.0, 60.0], [1.0, 0.0], color=["#9e2a2b", "#1b5e20"], s=48, zorder=5)

    ax1.annotate(
        r"$\alpha_{\mathrm{EA}} = \pi/4,\; C=1$",
        xy=(45.0, 1.0), xytext=(31.5, 0.86),
        arrowprops=dict(arrowstyle="->", color="#9e2a2b", lw=1.1),
        fontsize=9.2, color="#7a1c1c", weight="bold",
    )
    ax1.annotate(
        r"$\alpha_{\mathrm{un}} = \pi/3,\; C=0$" + "\n(T-magic onset)",
        xy=(60.0, 0.0), xytext=(64.0, 0.16),
        arrowprops=dict(arrowstyle="->", color="#1b5e20", lw=1.2),
        fontsize=9.0, color="#144d19", weight="bold",
    )
    ax1.annotate(
        r"$15^\circ$ Gap",
        xy=(52.5, 0.90), ha="center", fontsize=10.0, weight="bold", color="#0d3b66",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#0d4f8b", alpha=0.95),
    )

    ax1.set_xlim(30.0, 90.0)
    ax1.set_ylim(-0.03, 1.06)
    ax1.set_xlabel(r"Rotation angle $\alpha$ (degrees)")
    ax1.set_ylabel(r"Minimum probe concurrence $C_{\min}(\alpha)$")
    ax1.set_title(r"(a) Exact $15^\circ$ Entanglement Gap $[\pi/4, \pi/3)$ for Pauli Triple")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=8.3)

    # Panel (b): Landau-type critical Hessian factor P(cos^2 alpha) & Z_3 symmetry-breaking branch
    deg_all = np.linspace(45.0, 90.0, 450)
    a_all = np.radians(deg_all)
    c2_all = np.cos(a_all) ** 2
    P_landau = (c2_all - 0.25) * (4.0 * c2_all**2 + 3.0 * c2_all + 2.0)

    # Compute exact Z_3 symmetry-breaking Bloch trajectory (r_x = r_y = u > 0, r_z >= 0, 2u^2 + z^2 = 1)
    # under the true adjoint Bloch action U_a(alpha) = e^{i alpha sigma_a} -> R_a(-2 alpha)!
    deg_br = np.linspace(60.0, 90.0, 181)
    z_branch = []
    u_branch = []
    for dval in deg_br:
        a = math.radians(dval)
        Rs = [bloch_rot(ax, -2.0 * a) for ax in ("x", "y", "z")]

        def signed_det(zv: float) -> float:
            uv = math.sqrt(max(0.0, 0.5 * (1.0 - zv * zv)))
            r = np.array([uv, uv, zv])
            return float(np.linalg.det(np.column_stack([R @ r for R in Rs])))

        if dval <= 60.0 + 1e-12:
            best_z = 1.0 / math.sqrt(3.0)
        elif dval >= 90.0 - 1e-12:
            best_z = 0.0
        else:
            # Locate sign change of signed_det on [0, 1/sqrt(3)] and refine via bisection to 1e-13!
            zs = np.linspace(0.0, 1.0 / math.sqrt(3.0), 400)
            vals = [signed_det(float(z)) for z in zs]
            lo, hi = 0.0, 1.0 / math.sqrt(3.0)
            found = False
            for idx in range(len(zs) - 1):
                if vals[idx] == 0.0:
                    lo = hi = float(zs[idx])
                    found = True
                    break
                if vals[idx] * vals[idx + 1] < 0.0:
                    lo, hi = float(zs[idx]), float(zs[idx + 1])
                    found = True
                    break
            assert found, f"No coplanarity root found at alpha={dval} deg"
            flo = signed_det(lo)
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                fmid = signed_det(mid)
                if flo * fmid <= 0.0:
                    hi = mid
                else:
                    lo, flo = mid, fmid
            best_z = 0.5 * (lo + hi)
        best_u = math.sqrt(max(0.0, 0.5 * (1.0 - best_z * best_z)))
        # Assert exact coplanarity AND CFS feasibility (s <= 1, F <= 0) at every plotted point!
        r_chk = np.array([best_u, best_u, best_z])
        assert abs(signed_det(best_z)) < 1e-10
        ca, sa = math.cos(a), math.sin(a)
        u1 = ca * sa * (r_chk[1] - r_chk[0]) + sa * sa * r_chk[2]
        u2 = ca * sa * (r_chk[2] - r_chk[1]) + sa * sa * r_chk[0]
        u3 = ca * sa * (r_chk[0] - r_chk[2]) + sa * sa * r_chk[1]
        x12, x23, x31 = ca**4 + u1**2, ca**4 + u2**2, ca**4 + u3**2
        s_chk = x12 + x23 + x31
        F_chk = 4.0 * x12 * x23 * x31 - (1.0 - s_chk) ** 2
        assert s_chk <= 1.0 + 1e-10 and F_chk <= 1e-10, f"Infeasible at {dval} deg: s={s_chk}, F={F_chk}"
        z_branch.append(best_z)
        u_branch.append(best_u)
    z_branch = np.array(z_branch)
    u_branch = np.array(u_branch)

    ax2_r = ax2.twinx()
    l1, = ax2.plot(deg_all, P_landau, color="#8b1e3f", lw=2.3, label=r"Landau factor $P(\cos^2\alpha)$ (left)")
    ax2.axhline(0.0, color="#555555", ls=":", lw=1.0)
    ax2.axvline(60.0, color="#1b5e20", ls="--", lw=1.2)
    l2, = ax2_r.plot(deg_br, z_branch, color="#1565c0", lw=2.2, label=r"Broken-$\mathbb{Z}_3$ $r_z(\alpha)$ (right)")
    l3, = ax2_r.plot(deg_br, u_branch, color="#e65100", lw=2.0, ls="-.", label=r"Broken-$\mathbb{Z}_3$ $r_x=r_y(\alpha)$ (right)")
    ax2_r.axhline(1.0 / math.sqrt(3.0), color="#1b5e20", ls=":", lw=1.0, alpha=0.75)
    ax2_r.scatter([60.0], [1.0 / math.sqrt(3.0)], color="#1b5e20", s=45, zorder=5)

    ax2.annotate(
        r"Critical point $\alpha_c = \pi/3$" + "\n" + r"$P(1/4)=0,\; r_x=r_y=r_z=1/\sqrt{3}$",
        xy=(60.0, 0.0), xytext=(65.0, 0.28),
        arrowprops=dict(arrowstyle="->", color="#1b5e20", lw=1.2),
        fontsize=8.8, color="#144d19", zorder=8,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#1b5e20", alpha=1.0),
    )

    ax2.set_xlim(45.0, 90.0)
    ax2.set_ylim(-0.62, 1.25)
    ax2_r.set_ylim(-0.04, 0.85)
    ax2.set_xlabel(r"Rotation angle $\alpha$ (degrees)")
    ax2.set_ylabel(r"Landau cubic $P(\cos^2\alpha)$", color="#8b1e3f")
    ax2_r.set_ylabel(r"Optimal unassisted Bloch coordinates $(r_x, r_z)$", color="#1565c0")
    ax2.set_title(r"(b) Landau Critical Sign Flip & Spontaneous $\mathbb{Z}_3$ Breaking")
    ax2.grid(True, ls=":", alpha=0.45)
    lines = [l1, l2, l3]
    ax2.legend(lines, [ln.get_label() for ln in lines], loc="lower left", frameon=True, framealpha=0.92)

    fig.savefig(OUT_DIR / "fig1_entanglement_gap_and_concurrence.png")
    plt.close(fig)


def fig2_min_entropy_schmidt_staircase() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.55), constrained_layout=True)

    # Panel (a): Quantized Weyl-Heisenberg Schmidt-rank staircase vs continuous min-entropy ceiling
    d_colors = {2: "#1b9e77", 3: "#d95f02", 4: "#7570b3", 6: "#e7298a"}
    for d, col in d_colors.items():
        n = d * d
        L_grid = np.linspace(1.0, float(d), 250)
        k_cont = n * (1.0 - 1.0 / (d * L_grid))
        # Normalize fraction excluded k / n so all dimensions compare cleanly on [0.45, 1.0]
        ax1.plot(L_grid / d, k_cont / n, color=col, lw=2.0, alpha=0.85, label=rf"$d={d}$ ($n={n}$): ceiling")
        divs = [r for r in range(1, d + 1) if d % r == 0]
        xs = [r / d for r in divs]
        ys = [(n - d // r) / n for r in divs]
        ax1.scatter(xs, ys, color=col, s=58, edgecolor="black", linewidth=0.7, zorder=5)

    ax1.annotate(
        "Exact saturation at every\n" + r"divisor $r \mid d$: $k_{\max}(r) = d^2 - d/r$",
        xy=(0.5, 14.0 / 16.0), xytext=(0.48, 0.62),
        arrowprops=dict(arrowstyle="->", color="#333333", lw=1.1),
        fontsize=8.9,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#666666", alpha=0.92),
    )
    ax1.set_xlim(0.12, 1.04)
    ax1.set_ylim(0.46, 1.01)
    ax1.set_xlabel(r"Normalized min-entropy budget $2^{-H_{\min}(A|B)_\rho} / d$ (markers: $r/d$)")
    ax1.set_ylabel(r"Excluded channel fraction $k / n$")
    ax1.set_title(r"(a) Universal Unital Ceiling & Weyl–Heisenberg Staircase")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel (b): Quantitative entanglement witness -H_min(A|B) >= log2(n / (d(n-k)))
    for d, col in d_colors.items():
        n = d * d
        k_un = n - d
        ks = np.linspace(float(k_un), float(n - 1), 200)
        frac_gap = (ks - k_un) / (d - 1.0)  # normalized progress from unassisted ceiling to full EA
        wit = np.log2(n / (d * (n - ks)))
        ax2.plot(frac_gap, wit, color=col, lw=2.2, label=rf"$d={d}$ ($k \in [{k_un}, {n-1}]$, max $\log_2 d = {math.log2(d):.2f}$)")
        # Mark integer k values
        k_ints = np.arange(k_un, n)
        ax2.scatter((k_ints - k_un) / (d - 1.0), np.log2(n / (d * (n - k_ints))), color=col, s=36, zorder=5)

    ax2.axhline(0.0, color="#333333", ls="--", lw=1.0)
    ax2.set_xlim(-0.03, 1.04)
    ax2.set_ylim(-0.08, 2.75)
    ax2.set_xlabel(r"Normalized super-classical exclusion $(k - (d^2 - d)) / (d - 1)$")
    ax2.set_ylabel(r"Certified entanglement $-H_{\min}(A|B)_\rho$ (bits)")
    ax2.set_title(r"(b) Quantitative Entanglement Witness from $k$-Exclusion")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.savefig(OUT_DIR / "fig2_min_entropy_schmidt_staircase.png")
    plt.close(fig)


def fig3_algebra_leakage_and_pinch_exclusion() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.55), constrained_layout=True)

    # Panel (a): Exact Choi-Zanardi-Lewis isometry ||sigma_1 - sigma_2||_2^2 = (2/d) K(B_1, B_2)
    K_grid = np.linspace(0.0, 1.0, 200)
    cols = {2: "#0d4f8b", 3: "#2a9d8f", 4: "#e76f51", 5: "#6a4c93"}
    for d, col in cols.items():
        K_mub = 1.0 - 1.0 / d
        k_seg = np.linspace(0.0, K_mub, 120)
        ax1.plot(k_seg, (2.0 / d) * k_seg, color=col, lw=2.3, label=rf"$d={d}$ ($K_{{\mathrm{{MUB}}}} = {d-1}/{d}$)")
        ax1.scatter([K_mub], [(2.0 / d) * K_mub], color=col, s=60, edgecolor="black", linewidth=0.7, zorder=5)

    # Highlight d=4 M_2 (x) I_2 Zanardi-Lewis MASA range [m_A=1/2, M_A=3/4]
    ax1.axvspan(0.5, 0.75, color="#e76f51", alpha=0.14, label=r"$d=4$ $M_2\otimes I_2$ MASA band $[1/2, 3/4]$")
    ax1.annotate(
        r"MUB MASA apex:" + "\n" + r"$K = 1 - 1/d,\; \|\Delta\sigma\|_2^2 = 2(d-1)/d^2$",
        xy=(0.5, 0.5), xytext=(0.12, 0.56),
        arrowprops=dict(arrowstyle="->", color="#0d4f8b", lw=1.1),
        fontsize=8.8,
        bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#0d4f8b", alpha=0.92),
    )

    ax1.set_xlim(-0.02, 0.90)
    ax1.set_ylim(-0.02, 0.72)
    ax1.set_xlabel(r"Squared Zanardi–Lewis algebraic leakage $K(\mathcal{B}_1, \mathcal{B}_2)$")
    ax1.set_ylabel(r"Choi Hilbert–Schmidt squared distance $\|\sigma_{\mathcal{B}_1} - \sigma_{\mathcal{B}_2}\|_2^2$")
    ax1.set_title(r"(a) Exact Choi–Leakage Isometry for MASA Pinches")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.3)

    # Panel (b): Exact MUB MASA k-exclusion error floor p_err^(k) = k / (n * d) for n = d + 1
    for d, col in cols.items():
        n = d + 1
        ks = np.arange(1, n)
        errs = ks / (n * d)
        ax2.plot(ks / (n - 1.0), errs, "-o", color=col, lw=2.2, ms=6.2,
                 label=rf"$d={d},\; n={n}$ MUBs ($p_{{\mathrm{{err}}}}^{{(1)}} = 1/{n*d}$)")

    ax2.axhline(0.0, color="#9e2a2b", ls="--", lw=1.5, label=r"Unitary Weyl–Heisenberg ($p_{\mathrm{err}}=0$)")
    ax2.annotate(
        r"MASA Floor (Thm. 6.1c): $p_{\mathrm{err}}^{(k)} \geq \frac{k}{n d}$" + "\n" + r"General Pinches (Thm. 6.1a): $p_{\mathrm{err}}^{(k)} > 0$",
        xy=(0.50, 1.0 / 6.0), xytext=(0.43, 0.022),
        arrowprops=dict(arrowstyle="->", color="#0d4f8b", lw=1.2),
        fontsize=8.5, zorder=8,
        bbox=dict(boxstyle="round,pad=0.26", fc="white", ec="#555555", alpha=0.98),
    )
    ax2.set_xlim(-0.05, 1.05)
    ax2.set_ylim(-0.025, 0.37)
    ax2.set_xlabel(r"Normalized exclusion size $k / (n - 1)$ for $n = d + 1$ MUB MASAs")
    ax2.set_ylabel(r"Minimum average $k$-exclusion error $p_{\mathrm{err}}^{(k)}$")
    ax2.set_title(r"(b) Pinch No-Go Floor $k/(nd)$ Saturated by MUB MASAs")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.3)

    fig.savefig(OUT_DIR / "fig3_algebra_leakage_and_pinch_exclusion.png")
    plt.close(fig)


if __name__ == "__main__":
    fig1_entanglement_gap_and_concurrence()
    fig2_min_entropy_schmidt_staircase()
    fig3_algebra_leakage_and_pinch_exclusion()
    print("FIGURES_GENERATED_OK")
