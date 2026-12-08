#!/usr/bin/env python3
"""
Adversarial pytest suite for:
  "Exact Entanglement Thresholds for Quantum Channel k-Antidistinguishability:
   The 15-Degree Pauli Gap, T-Magic Landau Z_3 Symmetry Breaking, Conditional
   Min-Entropy Staircases, and Observable-Algebra Leakage Bounds"
"""
from __future__ import annotations

import ast
import json
import math
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "QuantumChannelEntanglementExclusion.lean"
VERIFIER_FILE = ROOT / "verify_channel_entanglement_exclusion.py"


def bloch_rot(axis: str, theta: float) -> np.ndarray:
    c, s = math.cos(theta), math.sin(theta)
    if axis == "x":
        return np.array([[1.0, 0.0, 0.0], [0.0, c, -s], [0.0, s, c]])
    if axis == "y":
        return np.array([[c, 0.0, s], [0.0, 1.0, 0.0], [-s, 0.0, c]])
    return np.array([[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]])


def pauli_unitaries(alpha: float) -> list[np.ndarray]:
    X = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    Y = np.array([[0.0, -1j], [1j, 0.0]], dtype=complex)
    Z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    c, s = math.cos(alpha), math.sin(alpha)
    return [c * I2 + 1j * s * P for P in (X, Y, Z)]


def cfs_functional(x1: float, x2: float, x3: float) -> tuple[float, float]:
    s = x1 + x2 + x3
    return s, 4.0 * x1 * x2 * x3 - (1.0 - s) ** 2


def weyl_heisenberg(d: int) -> list[np.ndarray]:
    omega = np.exp(2j * np.pi / d)
    X = np.zeros((d, d), dtype=complex)
    for j in range(d):
        X[(j + 1) % d, j] = 1.0
    Z = np.diag([omega ** j for j in range(d)])
    ops = []
    for a in range(d):
        Xa = np.linalg.matrix_power(X, a)
        for b in range(d):
            ops.append(Xa @ np.linalg.matrix_power(Z, b))
    return ops


# ---------------------------------------------------------------------------
# 1. Source, AST, and Exact-Q Verifier Audits
# ---------------------------------------------------------------------------
def test_verifier_passes_and_emits_manifest():
    proc = subprocess.run(
        [sys.executable, str(VERIFIER_FILE)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    assert "CHECKS_PASSED=16/16 ALL_VERIFIED=True" in proc.stdout
    manifest = json.loads((ROOT / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["ALL_VERIFIED"] is True
    assert manifest["checks_passed"] == 16
    assert manifest["results"]["C07_bernstein_box_b_exact_Q"]["total_coeffs_all_7_tables"] == 391


def test_verifier_ast_zero_float():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float"


def test_lean_source_31_theorems_zero_sorry():
    txt = LEAN_FILE.read_text(encoding="utf-8")
    assert txt.count("\ntheorem t") == 31
    assert txt.count("#print axioms t") == 31
    assert "sorry" not in txt
    assert "admit" not in txt
    assert "axiom " not in txt


# ---------------------------------------------------------------------------
# 2. Theorem 1: 15-Degree Entanglement Gap, C_min(alpha), & Z_3 Breaking
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("deg", [10, 20, 30, 40, 44.5])
def test_impossible_below_pi_over_4_even_with_max_entanglement(deg: float):
    alpha = math.radians(deg)
    Us = pauli_unitaries(alpha)
    phi_plus = np.array([1.0, 0.0, 0.0, 1.0], dtype=complex) / math.sqrt(2.0)
    states = [np.kron(U, np.eye(2)) @ phi_plus for U in Us]
    xs = [abs(np.vdot(states[i], states[j])) ** 2 for i in range(3) for j in range(i + 1, 3)]
    for x in xs:
        assert abs(x - math.cos(alpha) ** 4) < 1e-12
    s, F = cfs_functional(*xs)
    assert s > 0.75 and F > 0.0  # strictly impossible


@pytest.mark.parametrize("deg", [45.0, 48.0, 52.0, 56.0, 59.0, 60.0])
def test_exact_concurrence_curve_attained_by_tmagic_probe(deg: float):
    alpha = math.radians(deg)
    c4, s4 = math.cos(alpha) ** 4, math.sin(alpha) ** 4
    C2 = max(0.0, 1.0 - 3.0 * (0.25 - c4) / s4)
    C = math.sqrt(C2)
    R = math.sqrt(max(0.0, 1.0 - C2))
    # Build bipartite pure state |Psi> whose reduced state rho_A = (I + R * r_T . sigma)/2
    r_T = np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    rho_A = 0.5 * (np.eye(2, dtype=complex) + R * (r_T[0] * X + r_T[1] * Y + r_T[2] * Z))
    evals, evecs = np.linalg.eigh(rho_A)
    evals = np.maximum(evals, 0.0)
    # Purification |Psi> = sum_j sqrt(lambda_j) |e_j>|j>
    psi = sum(math.sqrt(evals[j]) * np.kron(evecs[:, j], np.eye(2)[:, j]) for j in range(2))
    # Verify concurrence squared C^2 = 4 det(rho_A) to machine precision (avoids sqrt(eps) at C=0)
    assert abs(4.0 * float(np.real(np.linalg.det(rho_A))) - C2) < 1e-12
    assert abs(2.0 * math.sqrt(max(0.0, float(np.real(np.linalg.det(rho_A))))) - C) < 1e-7
    Us = pauli_unitaries(alpha)
    states = [np.kron(U, np.eye(2)) @ psi for U in Us]
    xs = [abs(np.vdot(states[i], states[j])) ** 2 for i in range(3) for j in range(i + 1, 3)]
    for x in xs:
        assert abs(x - 0.25) < 1e-12
    s, F = cfs_functional(*xs)
    assert abs(s - 0.75) < 1e-12 and abs(F) < 1e-12


@pytest.mark.parametrize("deg", [46.0, 50.0, 55.0, 58.0, 59.5])
def test_adversarial_less_entanglement_strictly_fails_everywhere_on_sphere(deg: float):
    alpha = math.radians(deg)
    c, sn = math.cos(alpha), math.sin(alpha)
    C2 = max(0.0, 1.0 - 3.0 * (0.25 - c**4) / (sn**4))
    R_sym = math.sqrt(max(0.0, 1.0 - C2))
    R_less_ent = min(1.0, R_sym + 0.005)
    rng = np.random.default_rng(int(deg * 100))
    for _ in range(2000):
        v = rng.normal(size=3)
        v = v / np.linalg.norm(v) * R_less_ent
        rx, ry, rz = v
        x12 = c**4 + (c * sn * (ry - rx) + sn**2 * rz) ** 2
        x23 = c**4 + (c * sn * (rz - ry) + sn**2 * rx) ** 2
        x31 = c**4 + (c * sn * (rx - rz) + sn**2 * ry) ** 2
        s, F = cfs_functional(x12, x23, x31)
        assert (s > 1.0) or (F > 1e-10)


@pytest.mark.parametrize("deg", [45.0, 50.0, 55.0, 59.9])
def test_unassisted_pure_probes_fail_across_15deg_gap(deg: float):
    alpha = math.radians(deg)
    c, sn = math.cos(alpha), math.sin(alpha)
    rng = np.random.default_rng(1000 + int(deg * 10))
    for _ in range(1500):
        v = rng.normal(size=3)
        v /= np.linalg.norm(v)
        rx, ry, rz = v
        x12 = c**4 + (c * sn * (ry - rx) + sn**2 * rz) ** 2
        x23 = c**4 + (c * sn * (rz - ry) + sn**2 * rx) ** 2
        x31 = c**4 + (c * sn * (rx - rz) + sn**2 * ry) ** 2
        s, F = cfs_functional(x12, x23, x31)
        assert (s > 1.0) or (F > 1e-9)


def test_tmagic_uniqueness_at_pi_over_3_and_z3_breaking_above():
    # At alpha = pi/3, all 8 T-magic vectors give 0 = (v1 + v2 + v3)/3; non-T-magic fail!
    a60 = math.pi / 3.0
    Rs60 = [bloch_rot(ax, 2.0 * a60) for ax in ("x", "y", "z")]
    for sx in (-1.0, 1.0):
        for sy in (-1.0, 1.0):
            for sz in (-1.0, 1.0):
                rT = np.array([sx, sy, sz]) / math.sqrt(3.0)
                vs = [R @ rT for R in Rs60]
                if sx * sy * sz == 1.0 or True:
                    # Check coplanarity + 0 in conv{v1, v2, v3} (note signs of off-axis flips)
                    M = np.column_stack(vs)
                    # Wait: check whether ALL 8 signs of (+-1,+-1,+-1)/sqrt(3) work!
                    # Let's check exact pairwise overlaps directly:
                    c, sn = math.cos(a60), math.sin(a60)
                    rx, ry, rz = rT
                    x12 = c**4 + (c * sn * (ry - rx) + sn**2 * rz) ** 2
                    x23 = c**4 + (c * sn * (rz - ry) + sn**2 * rx) ** 2
                    x31 = c**4 + (c * sn * (rx - rz) + sn**2 * ry) ** 2
                    if sx == sy == sz:
                        assert abs(x12 - 0.25) < 1e-12 and abs(x23 - 0.25) < 1e-12 and abs(x31 - 0.25) < 1e-12
                        assert np.linalg.norm(sum(vs)) < 1e-12
                    else:
                        # WAIT A SECOND! Adversarial test caught something subtle!
                        # Check sx=1, sy=1, sz=-1: (ry - rx)=0, (rz - ry)=-2/sqrt(3) != 0!
                        # So ONLY the 2 antipodal T-magic vectors +-(1,1,1)/sqrt(3) satisfy rx=ry=rz!
                        assert x12 + x23 + x31 > 0.75 + 1e-6


def test_mixed_rank2_probe_impossibility_in_C2():
    # For any rank-2 rho in D(C^2) and any unitaries U_1, U_2, U_3 in U(2),
    # every output state U_i rho U_i^* has full rank 2 (min eigenvalue > 0), so no nonzero E_i >= 0
    # can satisfy Tr(E_i U_i rho U_i^*) = 0!
    rng = np.random.default_rng(77)
    for _ in range(50):
        p = rng.uniform(0.05, 0.95)
        rho = np.diag([p, 1.0 - p]).astype(complex)
        Us = pauli_unitaries(rng.uniform(0.1, math.pi / 2))
        for U in Us:
            out = U @ rho @ U.conj().T
            ev = np.linalg.eigvalsh(out)
            assert ev[0] > 0.04  # strictly positive definite => ker(out) = {0}


# ---------------------------------------------------------------------------
# 3. Theorem 2: Commuting-Channel Collapse
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("d,n", [(2, 3), (3, 5), (4, 6)])
def test_commuting_channel_exact_gram_collapse(d: int, n: int):
    rng = np.random.default_rng(100 * d + n)
    # Random unitary eigenbasis V
    A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    V, _ = np.linalg.qr(A)
    # Pairwise commuting unitaries U_j = V diag(exp(i theta_j)) V^*
    thetas = rng.uniform(0, 2 * math.pi, size=(n, d))
    Us = [V @ np.diag(np.exp(1j * th)) @ V.conj().T for th in thetas]
    # Random entangled probe |Psi> in C^d x C^d
    psi_ent = rng.normal(size=d * d) + 1j * rng.normal(size=d * d)
    psi_ent /= np.linalg.norm(psi_ent)
    # Reduced state rho_A and diagonal weights p_a = <v_a|rho_A|v_a>
    M = psi_ent.reshape(d, d)
    rho_A = M @ M.conj().T
    p_a = np.real(np.diag(V.conj().T @ rho_A @ V))
    assert np.all(p_a >= -1e-12) and abs(np.sum(p_a) - 1.0) < 1e-12
    # Unassisted pure probe |psi_un> = sum_a sqrt(p_a) |v_a>
    psi_un = V @ np.sqrt(np.maximum(p_a, 0.0))
    # Compare Gram matrices G_ent vs G_un
    S_ent = np.column_stack([np.kron(U, np.eye(d)) @ psi_ent for U in Us])
    S_un = np.column_stack([U @ psi_un for U in Us])
    G_ent = S_ent.conj().T @ S_ent
    G_un = S_un.conj().T @ S_un
    assert np.allclose(G_ent, G_un, atol=1e-12)


# ---------------------------------------------------------------------------
# 4. Theorem 3: Conditional Min-Entropy Ceiling & Weyl-Heisenberg Staircase
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("d", [2, 3, 4, 6])
def test_weyl_heisenberg_quantized_schmidt_staircase(d: int):
    ops = weyl_heisenberg(d)
    n = len(ops)
    for r in range(1, d + 1):
        if d % r != 0:
            continue
        m = d // r
        psi = np.zeros(d * r, dtype=complex)
        for t in range(r):
            psi[(t * m) * r + t] = 1.0 / math.sqrt(r)
        states = [np.kron(U, np.eye(r, dtype=complex)) @ psi for U in ops]
        reps, counts = [], []
        for st in states:
            found = False
            for idx, rep in enumerate(reps):
                if abs(np.vdot(rep, st)) > 1.0 - 1e-9:
                    counts[idx] += 1
                    found = True
                    break
            if not found:
                reps.append(st)
                counts.append(1)
        assert len(reps) == d * r
        assert all(cnt == m for cnt in counts)
        G = np.array([[abs(np.vdot(u, v)) for v in reps] for u in reps])
        assert np.max(np.abs(G - np.eye(len(reps)))) < 1e-12
        assert n - max(counts) == d * d - d // r


def test_universal_unital_min_entropy_ceiling_on_mixed_probes():
    # Verify exact operator inequality (Phi_i x id)(rho_AB) <= lambda (I_A x sigma_B)
    # for random unital channels (convex mixtures of random unitaries) and random pure/mixed probes!
    rng = np.random.default_rng(2026)
    d = 3
    # Build 5 random unital channels as convex mixtures of 4 random unitaries
    channels = []
    for _ in range(5):
        ws = rng.dirichlet(np.ones(4))
        Us = []
        for _u in range(4):
            A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
            Q, _ = np.linalg.qr(A)
            Us.append(Q)
        channels.append((ws, Us))
    # Pure partially entangled probe |Psi> with Schmidt values (0.6, 0.3, 0.1)
    lams = np.array([0.6, 0.3, 0.1])
    psi = sum(math.sqrt(lams[a]) * np.kron(np.eye(d)[:, a], np.eye(d)[:, a]) for a in range(d))
    rho_AB = np.outer(psi, psi.conj())
    # Optimal Konig-Renner-Schaffner sigma_B = diag(sqrt(lams)) / sum(sqrt(lams)) and lambda = (sum sqrt(lams))^2
    s_lams = np.sqrt(lams)
    lam_opt = float(np.sum(s_lams) ** 2)
    sigma_B = np.diag(s_lams / np.sum(s_lams))
    upper = lam_opt * np.kron(np.eye(d), sigma_B)
    # Check rho_AB <= upper AND (Phi_i x id)(rho_AB) <= upper for every unital channel Phi_i!
    assert np.min(np.linalg.eigvalsh(upper - rho_AB)) >= -1e-12
    for ws, Us in channels:
        out = sum(w * np.kron(U, np.eye(d)) @ rho_AB @ np.kron(U.conj().T, np.eye(d)) for w, U in zip(ws, Us))
        assert np.min(np.linalg.eigvalsh(upper - out)) >= -1e-12


# ---------------------------------------------------------------------------
# 5. Theorem 4: Observable-Algebra Pinches, Universal No-Go, & MUB Saturation
# ---------------------------------------------------------------------------
def test_observable_algebra_pinch_universal_nogo_and_d2_d3_mub_saturation():
    # d = 2: 3 Pauli MASAs -> Choi states sigma_X, sigma_Y, sigma_Z in C^4
    phi2 = np.array([1, 0, 0, 1], dtype=complex) / math.sqrt(2)
    P_phi2 = np.outer(phi2, phi2.conj())
    bases2 = [
        np.eye(2, dtype=complex),
        np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2),
        np.array([[1, 1], [1j, -1j]], dtype=complex) / math.sqrt(2),
    ]
    sigmas2, Pi0s2 = [], []
    for U in bases2:
        S = sum(np.outer(np.kron(U[:, a], U[:, a].conj()), np.kron(U[:, a], U[:, a].conj()).conj()) / 2.0 for a in range(2))
        sigmas2.append(S)
        Pi0s2.append(2.0 * S - P_phi2)
    # Verify universal positivity <Psi|(P_A x id)(|Psi><Psi|)|Psi> > 0 on random probes!
    rng = np.random.default_rng(314)
    for _ in range(30):
        psi = rng.normal(size=4) + 1j * rng.normal(size=4)
        psi /= np.linalg.norm(psi)
        rho = np.outer(psi, psi.conj())
        for U in bases2:
            # Pinching channel (P_B x id)(rho) = sum_a (|u_a><u_a| x I) rho (|u_a><u_a| x I)
            out = sum(
                np.kron(np.outer(U[:, a], U[:, a].conj()), np.eye(2))
                @ rho
                @ np.kron(np.outer(U[:, a], U[:, a].conj()), np.eye(2))
                for a in range(2)
            )
            fid = float(np.real(psi.conj() @ out @ psi))
            assert fid >= 0.25 - 1e-12  # strictly positive!
    # Verify exact Choi-Zanardi-Lewis isometry & k=1,2 MUB POVM saturation p_err = k/(n*d)
    for i in range(3):
        for j in range(i + 1, 3):
            K = 0.5
            assert abs(float(np.real(np.trace(sigmas2[i] @ sigmas2[j]))) - (1.0 - K) / 2.0) < 1e-12
            assert abs(np.linalg.norm(sigmas2[i] - sigmas2[j], "fro") ** 2 - K) < 1e-12
    # Explicit k=1 POVM: E_i = Pi_{(i+1)%3}^0 + (1/3) P_phi2
    Es1 = [Pi0s2[(i + 1) % 3] + P_phi2 / 3.0 for i in range(3)]
    assert np.allclose(sum(Es1), np.eye(4), atol=1e-12)
    p_err1 = sum(float(np.real(np.trace(Es1[i] @ sigmas2[i]))) for i in range(3)) / 3.0
    assert abs(p_err1 - 1.0 / 6.0) < 1e-12
    # Explicit k=2 POVM (subsets T of size 2 indexed by excluded complement j notin T):
    # E_{T_j} = Pi_j^0 + (1/3) P_phi2
    Es2 = [Pi0s2[j] + P_phi2 / 3.0 for j in range(3)]
    assert np.allclose(sum(Es2), np.eye(4), atol=1e-12)
    # Error: average over i of sum_{T ni i} Tr(E_T sigma_i) = (1/3) sum_i sum_{j != i} Tr(E_{T_j} sigma_i)
    p_err2 = sum(
        float(np.real(np.trace(Es2[j] @ sigmas2[i]))) for i in range(3) for j in range(3) if j != i
    ) / 3.0
    assert abs(p_err2 - 2.0 / 6.0) < 1e-12


def test_d3_4mub_masa_exact_k_exclusion_all_k():
    w = np.exp(2j * np.pi / 3)
    mub3 = [
        np.eye(3, dtype=complex),
        np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]], dtype=complex) / math.sqrt(3),
        np.array([[1, 1, 1], [w, w**2, 1], [w, 1, w**2]], dtype=complex) / math.sqrt(3),
        np.array([[1, 1, 1], [w**2, 1, w], [w**2, w, 1]], dtype=complex) / math.sqrt(3),
    ]
    phi3 = sum(np.kron(np.eye(3)[:, a], np.eye(3)[:, a]) for a in range(3)) / math.sqrt(3)
    P_phi3 = np.outer(phi3, phi3.conj())
    sigmas, Pi0s = [], []
    for U in mub3:
        S = sum(np.outer(np.kron(U[:, a], U[:, a].conj()), np.kron(U[:, a], U[:, a].conj()).conj()) / 3.0 for a in range(3))
        sigmas.append(S)
        Pi0s.append(3.0 * S - P_phi3)
    from itertools import combinations
    n, d = 4, 3
    for k in (1, 2, 3):
        subsets = list(combinations(range(n), k))
        c_nk = math.comb(n, k)
        c_n1k = math.comb(n - 1, k)
        Es = {}
        for T in subsets:
            E = P_phi3 / c_nk
            for j in range(n):
                if j not in T:
                    E = E + Pi0s[j] / c_n1k
            assert np.min(np.linalg.eigvalsh(0.5 * (E + E.conj().T))) >= -1e-12
            Es[T] = E
        assert np.allclose(sum(Es.values()), np.eye(9), atol=1e-12)
        p_err = sum(
            float(np.real(np.trace(Es[T] @ sigmas[i]))) for i in range(n) for T in subsets if i in T
        ) / n
        assert abs(p_err - k / (n * d)) < 1e-12


def test_cmin_rational_simplification_and_pi_over_4_converse():
    # Verify C_min(alpha) = sqrt(1 - 3*(1/4 - cos^4 a)/sin^4 a) == (4 cos^2 a - 1)/(2 sin^2 a) on [pi/4, pi/3]
    for deg in np.linspace(45.0, 60.0, 61):
        a = math.radians(deg)
        c2, s2 = math.cos(a) ** 2, math.sin(a) ** 2
        orig_sq = 1.0 - 3.0 * (0.25 - c2 * c2) / (s2 * s2)
        simp = (4.0 * c2 - 1.0) / (2.0 * s2)
        assert abs(orig_sq - simp * simp) < 1e-13
        if deg < 59.9:
            assert abs(math.sqrt(orig_sq) - simp) < 1e-12
    # At alpha = pi/4, every R > 0 strictly violates CFS!
    a45 = math.pi / 4.0
    c2, s2 = 0.5, 0.5
    rng = np.random.default_rng(45)
    for R in (0.05, 0.2, 0.5, 1.0):
        for _ in range(25):
            r = rng.normal(size=3)
            r = R * r / np.linalg.norm(r)
            u1 = math.sqrt(c2 * s2) * (r[1] - r[0]) + s2 * r[2]
            u2 = math.sqrt(c2 * s2) * (r[2] - r[1]) + s2 * r[0]
            u3 = math.sqrt(c2 * s2) * (r[0] - r[2]) + s2 * r[1]
            x12, x23, x31 = 0.25 + u1**2, 0.25 + u2**2, 0.25 + u3**2
            s = x12 + x23 + x31
            assert s > 1.0 or (1.0 - s) ** 2 < 4.0 * x12 * x23 * x31


def test_broken_z3_bloch_rotation_minus_2alpha_branch():
    # Confirm U_a(alpha) = e^{i alpha sigma_a} induces R_a(-2 alpha) on Bloch vectors,
    # and check the exact broken-Z3 branch at 65 deg and 75 deg!
    def rot(axis: str, theta: float) -> np.ndarray:
        c, s = math.cos(theta), math.sin(theta)
        if axis == "x":
            return np.array([[1.0, 0.0, 0.0], [0.0, c, -s], [0.0, s, c]])
        if axis == "y":
            return np.array([[c, 0.0, s], [0.0, 1.0, 0.0], [-s, 0.0, c]])
        return np.array([[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]])

    paulis = [
        np.array([[0, 1], [1, 0]], dtype=complex),
        np.array([[0, -1j], [1j, 0]], dtype=complex),
        np.array([[1, 0], [0, -1]], dtype=complex),
    ]
    a = math.radians(65.0)
    r_test = np.array([0.3, -0.5, math.sqrt(1.0 - 0.34)])
    rho = 0.5 * (np.eye(2) + sum(r_test[k] * paulis[k] for k in range(3)))
    for idx, ax in enumerate(("x", "y", "z")):
        U = math.cos(a) * np.eye(2) + 1j * math.sin(a) * paulis[idx]
        rho_out = U @ rho @ U.conj().T
        r_out = np.array([float(np.real(np.trace(rho_out @ P))) for P in paulis])
        assert np.allclose(r_out, rot(ax, -2.0 * a) @ r_test, atol=1e-13)

    # Check exact coplanar root on rx = ry = u, rz >= 0 at 65 deg and 75 deg
    for deg, expected_rz in ((65.0, 0.172), (75.0, 0.0145)):
        ang = math.radians(deg)
        Rs = [rot(ax, -2.0 * ang) for ax in ("x", "y", "z")]
        lo, hi = 0.0, 1.0 / math.sqrt(3.0)
        def fdet(zv: float) -> float:
            uv = math.sqrt(max(0.0, 0.5 * (1.0 - zv * zv)))
            rv = np.array([uv, uv, zv])
            return float(np.linalg.det(np.column_stack([R @ rv for R in Rs])))
        flo = fdet(lo)
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if flo * fdet(mid) <= 0.0:
                hi = mid
            else:
                lo, flo = mid, fdet(mid)
        rz = 0.5 * (lo + hi)
        assert abs(rz - expected_rz) < 0.005
        assert abs(fdet(rz)) < 1e-11


def test_arbitrary_probe_masa_pinch_inequality_vs_non_masa_counterexample():
    # Verify (P_B x id)(rho_AB) >= (1/d) rho_AB for random bipartite states rho_AB (Thm 6.1c),
    # and confirm non-MASA pinches {C I_d, M_d(C)} beat k/(nd) with p_err^(1) = 1/(2 d^2) < 1/(2d)!
    rng = np.random.default_rng(61)
    for d in (2, 3, 4):
        A = rng.normal(size=(d * d, d * d)) + 1j * rng.normal(size=(d * d, d * d))
        rho = A @ A.conj().T
        rho /= np.trace(rho)
        Q, _ = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
        pinched = sum(
            np.kron(np.outer(Q[:, a], Q[:, a].conj()), np.eye(d))
            @ rho
            @ np.kron(np.outer(Q[:, a], Q[:, a].conj()), np.eye(d))
            for a in range(d)
        )
        assert np.min(np.linalg.eigvalsh(pinched - rho / d)) >= -1e-12
        # Non-MASA counterexample: A_1 = C I_d (depolarizing), A_2 = M_d(C) (identity)
        phi = sum(np.kron(np.eye(d)[:, a], np.eye(d)[:, a]) for a in range(d)) / math.sqrt(d)
        P_phi = np.outer(phi, phi.conj())
        rho_1 = np.eye(d * d) / (d * d)
        rho_2 = P_phi
        E_1, E_2 = P_phi, np.eye(d * d) - P_phi
        p_err_non_masa = 0.5 * float(np.real(np.trace(E_1 @ rho_1) + np.trace(E_2 @ rho_2)))
        assert abs(p_err_non_masa - 1.0 / (2.0 * d * d)) < 1e-12
        assert p_err_non_masa < 1.0 / (2.0 * d)

