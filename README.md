# Dipolar Past–Future Algebra
### *Hyperbolic Light-Cone Conservation, Masking–Amplification Hankel Exclusion, and Turán–Jensen Invariants — Machine-Verified in Lean 4*

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24639810.svg)](https://doi.org/10.5281/zenodo.24639810)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0%20%2B%20Mathlib4-blue.svg)](lean_project/)
[![Modules Verified](https://img.shields.io/badge/Modules-12%20Verified%20(0%20sorry)-brightgreen.svg)](lean_project/PastFutureAlgebra.lean)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-informational.svg)](lean_project/PastFutureAlgebra.lean)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--6194--1845-a6ce39.svg)](https://orcid.org/0009-0005-6194-1845)

**Date:** December 4, 2026  
**Formal Verification:** Lean 4 v4.36.0 + Mathlib4 (`12` unconditional modules, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`)  
**Series:** Dipolar Geometry

> [!NOTE]
> **Formal Scope & Arbitrary-`N` Hankel Exclusion Theorem:** Building on the classical Pólya (1927), Csordas–Norfolk–Varga (1986), and Griffin–Ono–Rolen–Zagier (2019) Turán–Jensen–Hamburger moment criteria, all 12 Lean 4 modules unconditionally verify: the Cayley–Clifford–Light-Cone unification, relativistic Cayley boost composition, degree-12 real-spectrum Hankel positivity, the **2×2 Masking vs. 3×3 Amplification Theorem**, **Module 12's Arbitrary-`N` Real-Spectrum Hankel Unmaskability Theorem** (`arbitrary_N_real_modes_hankel_unmaskable_exclusion`: for **any** `N : ℕ` real spectral atoms `(w_r, λ_r)` and any off-line conjugate pair `(z, conj z)` with `Im z ≠ 0`, the `2×2` Hankel Gram matrix on `span{P_N, X P_N}` has exact negative determinant `-4 (Im z)² |P_N(z)|⁴ < 0`, constructing an explicit degree-`≤ N+1` polynomial `Q` with `⟨Q, Q⟩_μ < 0` so no finite cloud of `N` real on-line zeros can ever mask an off-line pair at order `N + 2`), parity sign law `(-1)^p`, and North-Pole spectral preconditioning (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`). Proving `det H_k(ξ) > 0` for the completed infinite-rank Riemann `ξ` function remains an open global analytic problem outside these algebraic modules.

---

## 1. Geometric & Algebraic Proposal

### Hyperbolic Light Cone $`\leftrightarrow`$ Cayley–Poincaré Disk $`\leftrightarrow`$ Clifford Torus
Extending the North-Pole stereographic compactification of [`riemann-dipolar-geometry`](https://doi.org/10.5281/zenodo.24556170), any symmetric shift $`\pm \delta`$ along spectral scale $`t`$ defines hyperbolic light-cone modes $`(P, F) = (e^{-\delta t}, e^{+\delta t})`$ obeying $`P \cdot F = 1`$ and Cayley–Poincaré asymmetry $`u = (F - P)/(F + P) = \tanh(\delta t) \in (-1, 1)`$, with exact relativistic velocity addition $`\tanh(a+b) = \frac{\tanh a + \tanh b}{1 + \tanh a \tanh b}`$ and triple energy unification:

$$
E_{\text{Clifford}}(\delta, t) = \cosh^2(\delta t) + \sinh^2(\delta t) = \frac{F^2 + P^2}{2} = \frac{1 + u^2}{1 - u^2}, \qquad \frac{1 + u}{1 - u} = \frac{F}{P} = e^{2\delta t},
$$

locking every equatorial state via $`P + F = 2 \iff u = 0 \iff \delta = 0`$ ($`t \ne 0`$).

### The Hankel 2×2 Masking vs. 3×3 Amplification Theorem (`Modules 5 & 11`)
1. **Real On-Line Spectrum ($`w_i \ge 0, t_i \in \mathbb{R}`$):** Exact degree-12 Cauchy–Binet positivity:
   <br>$`\displaystyle \det H_3 = w_1 w_2 w_3 (t_1^2 - t_2^2)^2 (t_1^2 - t_3^2)^2 (t_2^2 - t_3^2)^2 \ge 0.`$
2. **Masking at Order 2 vs. Quadratic Amplification at Order 3:** Mixing **any** real on-line mode $`t_1 \in \mathbb{R}`$ with a single off-line pair $`\rho = \tfrac{1}{2} \pm \delta + i t_0`$ yields simultaneously:
   <br>$`\displaystyle H_2 = 2\bigl(t_1^2 - t_0^2 + \delta^2\bigr)^2 - 24 t_0^2 \delta^2, \qquad \det H_3 = -16 t_0^2 \delta^2 \Bigl((t_1^2 - t_0^2 + \delta^2)^2 + 4 t_0^2 \delta^2\Bigr)^2 \le 0.`$
   Whenever $`(t_1^2 - t_0^2 + \delta^2)^2 > 12 t_0^2 \delta^2`$ ($`t_0, \delta \ne 0`$), **the exact same spectral gap that masks the off-line pair into $`H_2 > 0`$ simultaneously amplifies its negative violation $`\det H_3 < 0`$ quadratically** (`hankel_2x2_masked_while_3x3_violated`), with $`0 \le \det H_3 \iff \delta = 0`$.
3. **Explicit Negative-Energy Witness & Parity Sign Law $`(-1)^p`$:**
   - Test vector $`v = (-(t_0^2 - \delta^2), 1)`$ achieves $`v^T H_2 v = -8 t_0^2 \delta^2 < 0`$ for all $`t_0, \delta \ne 0`$.
   - For $`p = 2`$ off-line pairs, $`(-16 t_1^2 \delta_1^2)(-16 t_2^2 \delta_2^2) = (16 t_1 \delta_1 t_2 \delta_2)^2 \ge 0`$, formally demonstrating why the full Sylvester–Hamburger cone ($`\det H_k \ge 0`$ for all $`k \ge 1`$) is structurally required.

---

## 2. Visual & Dynamical Evidence (2 Vector SVGs + 2 Live Animations)

### Animation 1: Equatorial Lock vs. Off-Line Violation Sweep
*Sweep of an off-line pair $`\delta`$ away from $`\delta = 0`$: Clifford–Cayley energy $`E(\delta) = (1+u^2)/(1-u^2) > 1`$ (left, blue) and Hankel violation $`H_2(\delta) = -16 t_0^2 \delta^2 < 0`$ (right, red).*
<p align="center">
  <img src="figures/animations/01_past_future_hankel_sweep.gif" alt="Past–Future Hankel Sweep Animation" width="100%" />
</p>

### Animation 2: Masking at Order 2 vs. Unmaskable Amplification at Order 3
*Live sweep of a real on-line mode $`t_1 \in [0, 2.5]`$ against a fixed off-line pair ($`t_0 = 1.35, \delta = 0.35`$): left curve ($`H_2`$) crosses above zero into green (masked), while right curve ($`\det H_3`$) remains strictly negative in red and plunges deeper precisely where $`H_2`$ is masked.*
<p align="center">
  <img src="figures/animations/02_unmaskable_3x3_hankel_vs_real_mode.gif" alt="Masking vs Amplification Animation" width="100%" />
</p>

![Figure 1: Dipolar Past–Future Algebra Landscape](figures/past_future_hankel_landscape.svg)

![Figure 2: Empirical Verification on Real Riemann xi(s) Moments](figures/fig2_xi_turan_hankel_moments.svg)

---

## 3. Formal Verification in Lean 4 (All 12 Modules, `0 sorry`) & Python $`\xi`$-Moment Verifier

| Mod. | Algebraic / Spectral Law Verified in Lean 4 |
| :-: | :--- |
| **1** | Functional symmetry vs. hyperbolic norm vs. Euclidean Hilbert rigidity ($`\cosh^2 + \sinh^2 = 1 \iff \delta = 0`$) |
| **2** | Cayley–Poincaré–Clifford energy identity $`E = (F^2+P^2)/2 = (1+u^2)/(1-u^2)`$ & equatorial rigidity |
| **3** | Light-cone conservation $`P \cdot F = 1`$, AM–GM rigidity, Turán–Jensen degree 2 & 3, 2×2/3×3 Cauchy–Binet |
| **4** | $`SO^+(1,1)`$ boost group, degree-12 $`\det H_3 = w_1 w_2 w_3 V^2`$, $`\Delta_4(H_4) = 27648`$, Sylvester 3×3 |
| **5** | Exact $`H_2 = -16 t_0^2 \delta^2`$ and unmaskable 3×3 violation $`0 \le \det H_3 \iff \delta = 0`$ |
| **6** | Explicit negative-energy witness $`v^T H_2 v = -8 t_0^2 \delta^2 < 0`$ and parity sign law $`(-1)^2 = +1`$ |
| **7–9** | North-Pole spectral preconditioning: Jacobi 2×2, Gershgorin 3×3, exact lower-triangular Cholesky band |
| **10** | **2×2 Masking vs. 3×3 Amplification Theorem** ($`H_2 > 0 \land \det H_3 < 0`$) & Cayley hyperbolic addition law |
| **11** | Synthesis theorem (`past_future_hankel_synthesis`) + `#print axioms` audit |
| **12** | **Complete `(N, M)` Multi-Pair & Arbitrary-`N` Hankel Exclusion (`∀ N M : ℕ`)**: annihilator $`R_{N,M}(X)=P_N(X)\prod_{j=1}^M((X-\mathrm{Re}\,\zeta_j)^2+(\mathrm{Im}\,\zeta_j)^2)`$ defeats multi-pair $`(-1)^p`$ parity cancellation with exact $`2\times 2`$ Gram determinant $`-4(\mathrm{Im}\,z_0)^2\vert\alpha_0\vert^2\vert R_{N,M}(z_0)\vert^4 < 0`$ & explicit witness $`\langle Q, Q\rangle_\mu < 0`$ |

- **Lean 4 Modules (`lean_project/PastFutureAlgebra/`):** `PastFuturePairExclusionAlgebra`, `PastFutureCompleteAlgebra`, `TuranJensenHankelBridge`, `HigherOrderPastFutureInvariants`, `OfflineHankelViolationLaw`, `GeneralParityHankelExclusion`, `NorthPolePreconditionerTheorems`, `NorthPoleGershgorinMargin`, `NorthPoleTriangularCholeskyBand`, `HankelMaskingVsAmplification`, `MasterPastFutureSynthesis`, `ArbitraryRealSpectrumHankelExclusion`.

### Reproducible Verification Commands

```bash
# 1. Formally verify all 12 Lean 4 modules (0 sorry)
cd lean_project
lake exe cache get
lake build

# 2. Run pure-Python Riemann xi Turán–Jensen–Hankel verifier & visuals
cd ..
python3 scripts/verify_xi_turan_hankel_moments.py
python3 scripts/generate_extended_visuals.py
```

---

## 4. Architecture of the Dipolar Geometry Series

0. **Umbrella Monograph & Computational Kernels ([`dipolar-geometry`](https://github.com/airoman/dipolar-geometry)):** Inductive $`2^k`$-D Cayley–Dickson tower, variational uniqueness & $`k=2\to 3\to 4`$ phase-transition classification, universal $`2^{k+1}`$-D Clifford Hinges, IEEE-754 precision bounds, and 20M SIMD branchless benchmarks (**10 Lean 4 modules**; hardware benchmark protocol in [`BENCHMARK_PROTOCOL.md`](https://github.com/airoman/dipolar-geometry/blob/main/docs/BENCHMARK_PROTOCOL.md)), paired with [`dipolar-gpu-shaders`](https://github.com/airoman/dipolar-gpu-shaders), [`dipolar-coquaternion-geometry`](https://github.com/airoman/dipolar-coquaternion-geometry) (16 modules), and [`dipolar-octonion-geometry`](https://github.com/airoman/dipolar-octonion-geometry) (16 modules).
1. **Geometric & Pólya–Jensen Moment Carrier ([`riemann-dipolar-geometry`](https://github.com/airoman/riemann-dipolar-geometry), DOI [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170)):** Stereographic North-Pole compactification on $`S^3`$, Pólya–Jensen `Module #6` integral $`\xi(s) = 2\int_0^\infty \Phi(u)\cosh((s-1/2)u)\,du`$, and Clifford Torus $`\mathbb{T}^2`$ dynamics (42 Lean 4 modules).
2. **Analytic & Scattering Engine ([`dipolar-singularity-resolution`](https://github.com/airoman/dipolar-singularity-resolution), DOI [`10.5281/zenodo.24639842`](https://doi.org/10.5281/zenodo.24639842)):** Unified resolution of classical singularities, algebraic no-go ($`0 \cdot \mathrm{inv}_0 \ne 1`$), Sokhotski–Plemelj / Feynman causal propagator, 2D Cauchy–Riemann harmonicity, Herglotz positivity, Cayley $`S`$-matrix unitarity ($`\vert S\vert^2 = 1`$), and certified branchless GPU primitives (16 Lean 4 modules).
3. **Quantum Complementarity & Hilbert Operators ([`double-slit-phase-geometry`](https://github.com/airoman/double-slit-phase-geometry), DOI [`10.5281/zenodo.24639898`](https://doi.org/10.5281/zenodo.24639898)):** Complex Hilbert Born superposition, commuting ($`\le 2`$) vs. Tsirelson ($`\le 2\sqrt{2}`$) operator CHSH bounds, Pauli $`\mathbb{C}^2\otimes\mathbb{C}^2`$ Bell saturation, unconditional $`U(2)`$ marginal no-signaling, and $`\mathbb{T}^2 \subset S^3`$ interferometry (**9 Lean 4 modules**).
4. **Spectral Moment Exclusion (`dipolar-past-future-algebra`, this repository):** Hyperbolic Light-Cone $`\leftrightarrow`$ Cayley–Poincaré $`\leftrightarrow`$ Clifford unification, 2×2 Masking vs. 3×3 Amplification Theorem, **Arbitrary-`N` Real-Spectrum Hankel Unmaskability (`∀ N : ℕ`, `G₀₀G₁₁ - G₀₁² = -4(Im z)²|P_N(z)|⁴ < 0`)**, parity sign law $`(-1)^p`$, and empirical verification on real Riemann $`\xi(s)`$ moments (**12 Lean 4 modules**).

## Manuscripts & Metadata
- **English Edition:** [`PDF`](papers/DIPOLAR_PAST_FUTURE_ALGEBRA.pdf) · [`Markdown`](papers/DIPOLAR_PAST_FUTURE_ALGEBRA.md) · [`LaTeX (.tex)`](papers/DIPOLAR_PAST_FUTURE_ALGEBRA.tex)
- **Spanish Edition:** [`PDF (ES)`](papers/ALGEBRA_DIPOLAR_PASADO_FUTURO_ES.pdf) · [`Markdown (ES)`](papers/ALGEBRA_DIPOLAR_PASADO_FUTURO_ES.md)
- **Citation & License:** [`CITATION.cff`](CITATION.cff) · [`LICENSE`](LICENSE) (Apache-2.0)
