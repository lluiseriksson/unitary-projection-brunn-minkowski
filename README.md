# Brunn-Minkowski Inequalities and Obstructions for Unitary Projection Valuations

Author: Lluis Eriksson
License: MIT

Companion formal verification and exact computational artifact for the manuscript *Brunn-Minkowski Inequalities and Obstructions for Unitary Projection Valuations*, addressing Problem 1.9 of the 2017 AIM Workshop on Symmetries in Convex Geometry (`http://aimpl.org/symconvgeomineq/1/`).

## Summary of Main Results

For a real $k$-dimensional subspace $E \in \mathrm{Gr}_k(\mathbb{C}^n)$, let $V_E(K) = \int_{U(n)} \mathrm{vol}_k(K \mid \phi(E))\,d\phi$.

1. **Theorem A (Exact expansions):** Closed-form expansions in the Bernig-Fu Hermitian intrinsic volume basis for all complex subspaces $V_{\mathbb{C}^m}$ (Wallis-binomial coefficients), all isotropic subspaces $V_{\mathbb{R}^k}$ (inverse-Wallis ratios), and all real codimension-2 subspaces $V_E$ ($k = 2n - 2$).
2. **Theorem B (Real and complex cylinder descent):** Preserves Brunn-Minkowski concavity under differentiation in $\mathbb{R}$- and $\mathbb{C}$-factors.
3. **Theorem C (Global refutation and Kähler obstructions):** Proves Brunn-Minkowski failure for every proper complex subspace $E = \mathbb{C}^m \subset \mathbb{C}^n$ ($1 \le m \le n - 1$) with constructive polydisk ratio $\frac{1}{2} + \frac{\pi}{8} \approx 0.892699 < 1$, plus explicit failure regimes in codimension 2 ($\cos^2\theta > \frac{5n+2}{9n-2}$) and degree 4 ($(n-2)(\cos^2\theta_1 + \cos^2\theta_2) + 12(n-1)\cos^2\theta_1\cos^2\theta_2 > 6n$).
4. **Theorem D (Local-to-global dichotomy at $B^{2n}$):** Exact $\mathcal{H}_{p,q}$ second-variation spectrum showing strict local concavity at the Euclidean ball for every $k \ge 3$ and every $E \in \mathrm{Gr}_k(\mathbb{C}^n)$.
5. **Theorem E (Full codimension-2 Aleksandrov-Fenchel and Brunn-Minkowski inequalities):** Establishes the full multilinear Aleksandrov-Fenchel inequality for arbitrary distinct convex bodies $K, L, M_1, \dots, M_{2n-4} \in \mathcal{K}(\mathbb{C}^n)$ for all $n \ge 3$ and $\frac{2}{3}c_0 \le c_1 \le \frac{4}{3}c_0$, hence for all $E \in \mathrm{Gr}_{2n-2}(\mathbb{C}^n)$ with $0 \le \cos^2\theta(E^\perp) \le \frac{n+1}{3n-1}$, with $C^\infty_+$ equality characterization and full mixed Brunn-Minkowski, log-concavity, and Hermitian isoperimetric corollaries.
6. **Theorem F (Universal Euclidean-balanced subspaces):** Proves existence and uniqueness, for every $n \ge 2$ and $2 \le k \le 2n - 2$, of a $U(n)$-orbit $E^*_{n,k}$ whose squared Kähler cosines are the simple zeros of the Jacobi polynomial $P_p^{(n-k',\,\epsilon-1/2)}(2z-1)$, yielding $V_{E^*_{n,k}} = \frac{\omega_k\omega_{2n-k}}{\binom{2n}{k}\omega_{2n}}\mu_k$.

## Verification Layers

- `verify/check_ast.py` and `verify/verify_zero_float.py`: Strict AST `(0, 0, 0)` exact rational (`fractions.Fraction`) certification across all 6 theorems.
- `verify/hp_check.py`: 60-digit `mpmath` certification of thresholds, Jacobi zeros, and hyperbolic real-rootedness.
- `tests/test_all.py`: `pytest -W error` suite with 6 adversarial negative controls.
- `lean/UnitaryBM.lean` and `lean/AuditAxioms.lean`: Pure `Init`-only Lean 4.36.0 machine-checked proofs of 28 exact algebraic theorems (`-DwarningAsError=true`, axioms strictly `[propext, Quot.sound]`).
- `paper/main.tex` and `paper/main.pdf`: Self-contained manuscript with zero LaTeX warnings.
