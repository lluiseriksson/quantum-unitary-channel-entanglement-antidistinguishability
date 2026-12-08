# Exact Entanglement Thresholds for Quantum Channel $k$-Antidistinguishability

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT

## Overview

This repository contains the complete LaTeX manuscript, standalone zero-import Lean 4.36.0 formalization, AST-pure zero-float exact-$\mathbb{Q}$ certification suite, adversarial `pytest` suite, and 300-DPI STIX figure generator for:

> **Exact Entanglement Thresholds for Quantum Channel $k$-Antidistinguishability: The $15^\circ$ Pauli Gap, $T$-Magic Landau $\mathbb{Z}_3$ Symmetry Breaking, Conditional Min-Entropy Staircases, and Observable-Algebra Leakage Bounds**

### Core Results
1. **Theorem 3.2 (Exact $15^\circ$ Entanglement Gap, Global Concurrence Law, and $T$-Magic Landau $\mathbb{Z}_3$ Symmetry Breaking):** For the symmetric Pauli unitary triple $\{e^{i\alpha X}, e^{i\alpha Y}, e^{i\alpha Z}\} \subset SU(2)$, conclusive channel exclusion is impossible for $\alpha < \pi/4$, admits a bipartite pure probe of concurrence $C$ for $\alpha \in [\pi/4, \pi/3]$ if and only if
   $$C \ge C_{\min}(\alpha) = \sqrt{1 - \frac{3(\frac{1}{4} - \cos^4\alpha)}{\sin^4\alpha}} = \frac{4\cos^2\alpha - 1}{2\sin^2\alpha}$$
   (certified globally over the full Bloch sphere via an exact circulant–Chebyshev overlap factorization, radial monotonicity, boundary-edge analytic checks, and 391 non-negative rational bivariate Bernstein coefficients), is uniquely attained along the two antipodal $\mathbb{Z}_3$-invariant $T$-magic axes $\vec{r}_\pm = \pm\frac{1}{\sqrt{3}}(1, 1, 1)$ (with all 8 $T$-magic vertices realized across the four relative axis-sign classes $\{e^{i\epsilon_a\alpha\sigma_a}\}$), and undergoes a Landau-type $\mathbb{Z}_3$ symmetry-breaking transition at $\alpha_c = \pi/3$ where the spherical Hessian eigenvalue factorizes as a multiple of $(4\cos^2\alpha - 1)(4\cos^4\alpha + 3\cos^2\alpha + 2)$.
2. **Theorem 4.1 (Commuting-Channel Collapse):** Any pairwise commuting unitary family in $U(d)$ exhibits zero entanglement advantage for all $k$-antidistinguishability tasks ($k \ge 1$).
3. **Theorem 5.1 (Universal Conditional Min-Entropy Ceiling & Weyl–Heisenberg Schmidt-Rank Staircase):** Every exact $k$-antidistinguishing protocol on $n$ unital quantum channels on $\mathbb{C}^d$ with bipartite probe $\rho_{AB}$ obeys $k \le n(1 - 2^{H_{\min}(A|B)_\rho}/d)$, turning $k > n(1 - 1/d)$ into a quantitative entanglement witness $-H_{\min}(A|B)_\rho \ge \log_2\frac{n}{d(n-k)}$. For the $d^2$ Weyl–Heisenberg unitaries, every divisor $r \mid d$ saturates $k_{\max}(r) = d^2 - d/r$ exactly.
4. **Theorem 6.1 (Observable-Algebra Pinching Channels: Universal No-Go & Zanardi–Lewis Leakage Saturation):** No finite family of $n \ge 2$ unital $*$-subalgebra conditional expectations $\{\mathbb{P}_{\mathcal{A}_i}\}$ admits exact $k$-exclusion ($k \ge 1$) for any probe or entanglement. For MASA pinches probed by $\ket{\Phi_d^+}$, the Choi Hilbert–Schmidt distance equals $\sqrt{2/d}$ times the Zanardi–Lewis leakage metric $\sqrt{K(\mathcal{B}_1, \mathcal{B}_2)}$, and for arbitrary bipartite probes $\rho_{AB}$ the average MASA $k$-exclusion error satisfies $p_{\mathrm{err}}^{(k)} \ge k/(nd)$, attained exactly by $\ket{\Phi_d^+}$ on $n \le d + 1$ mutually unbiased MASAs.

## Reproducibility
- **Lean 4.36.0 (`0` placeholders, `0 Classical.choice`, `31` theorems):**
  ```bash
  lean -DwarningAsError=true lean/QuantumChannelEntanglementExclusion.lean
  ```
- **AST-pure exact-$\mathbb{Q}$ verifier (`16/16` checks + `391/391` Bernstein coefficients):**
  ```bash
  python3 verify_channel_entanglement_exclusion.py
  ```
- **Adversarial test suite:**
  ```bash
  pytest -q tests/test_adversarial.py
  ```
- **Figures & Paper:**
  ```bash
  python3 scripts/generate_figures.py
  cd paper && pdflatex -interaction=nonstopmode main.tex
  ```
