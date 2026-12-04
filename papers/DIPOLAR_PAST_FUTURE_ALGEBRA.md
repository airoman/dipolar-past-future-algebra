# Dipolar Past–Future Algebra: Light-Cone Conservation, Unmaskable Hankel Exclusion, and Cayley–Clifford Unification — Machine-Verified in Lean 4

**Author:** Mariano Martín Ramírez Tamayo  
**Affiliation:** Independent Researcher (Computer Engineering studies, Universidad Autónoma Metropolitana (UAM) Azcapotzalco, Mexico)  
**ORCID:** [0009-0005-6194-1845](https://orcid.org/0009-0005-6194-1845) · **Date:** November 28, 2026 · **MSC 2020:** 11M26, 44A60, 15B05, 68V20  
**Formal Verification:** Lean 4 v4.36.0 + Mathlib4 (`12` unconditional modules, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`) · **Series:** Dipolar Geometry · **DOI:** [`10.5281/zenodo.24639811`](https://doi.org/10.5281/zenodo.24639811)

---

## Abstract

We develop a self-contained algebraic and moment-determinant framework for hyperbolic light-cone dipolar pairs $`(P, F) = (e^{-\delta t}, e^{+\delta t})`$ and their Hankel–Turán–Jensen hierarchies, unconditionally machine-verified across **12 Lean 4 + Mathlib4 modules (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`)**. Building upon the geometric compactification of [`riemann-dipolar-geometry`](https://doi.org/10.5281/zenodo.24556170), we unify hyperbolic light-cone conservation ($`P \cdot F = 1`$), Cayley–Poincaré relativistic addition, and Clifford Torus equatorial rigidity; prove exact degree-12 real-spectrum Cauchy–Binet Hankel positivity ($`\det H_3 \ge 0`$) versus the **2×2 Masking vs. 3×3 Amplification Theorem**; prove **Module 12's Arbitrary-`N` Real-Spectrum Hankel Unmaskability Theorem** (`arbitrary_N_real_modes_hankel_unmaskable_exclusion`), showing that for **any** number $`N \in \mathbb{N}`$ of real spectral atoms $`(w_r, \lambda_r)`$ and any off-line conjugate pair $`(z, \bar{z})`$ ($`\mathrm{Im}\,z \ne 0`$), the nodal annihilator $`P_N(X) = \prod_{r=1}^N (X - \lambda_r)`$ yields an exact negative $`2\times 2`$ Hankel Gram determinant $`G_{00}G_{11} - G_{01}^2 = -4(\mathrm{Im}\,z)^2\vert P_N(z)\vert^4 < 0`$ and an explicit degree-$`\le N+1`$ negative-energy polynomial witness $`\langle Q, Q\rangle_\mu < 0`$; construct the $`(-1)^p`$ parity sign law and three North-Pole spectral preconditioning layers; and corroborate these invariants empirically on real Riemann $`\xi(s)`$ moments.

**Keywords:** Hyperbolic light-cone algebra; Cayley–Clifford unification; Hankel determinants; Turán–Jensen inequalities; Hamburger moment problem; spectral preconditioning; Lean 4 formal verification.

---

## 1. Introduction: Hyperbolic Light-Cone Algebra & Principal Theorems

Within our unified [`dipolar-geometry`](https://github.com/airoman/dipolar-geometry) program—born from eliminating singular `if`-branch stalls in GPU/SIMD hyperbolic and rotor pipelines while preserving 100% algebraic exactness—symmetric shifts $`\pm\delta`$ across a spectral axis define conjugate light-cone scaling modes $`(P, F) = (e^{-\delta t}, e^{+\delta t})`$ whose hyperbolic asymmetry $`u = \tanh(\delta t) \in (-1, 1)`$ bridges differential geometry and classical moment theory. Across our 12 Lean 4 modules, we prove four core structural theorems (including arbitrary-$`N`$ real-spectrum Hankel unmaskability in Module 12):

1. **Cayley–Clifford–Light-Cone Energy Identity & Hyperbolic Addition (`Modules 1–3, 10`):**
   <br>$`\displaystyle E_{\text{Clifford}}(\delta, t) = \cosh^2(\delta t) + \sinh^2(\delta t) = \frac{F^2 + P^2}{2} = \frac{1 + u^2}{1 - u^2}, \qquad \tanh(a+b) = \frac{\tanh a + \tanh b}{1 + \tanh a \tanh b},`$
   with exact multiplicative conservation $`P \cdot F = 1`$ and equatorial rigidity $`P + F = 2 \iff u = 0 \iff \delta = 0`$ ($`t \ne 0`$).

2. **Real-Spectrum Hankel Positivity vs. 2×2 Masking / 3×3 Amplification Theorem (`Modules 4, 5, 10`):**
   For any 3 real spectral modes with weights $`w_i \ge 0`$, the 3×3 Hankel determinant satisfies the exact degree-12 Cauchy–Binet identity $`\det H_3 = w_1 w_2 w_3 (t_1^2 - t_2^2)^2 (t_1^2 - t_3^2)^2 (t_2^2 - t_3^2)^2 \ge 0`$. Conversely, mixing **any** real on-line mode $`t_1 \in \mathbb{R}`$ with a single off-line pair $`\rho = \tfrac{1}{2} \pm \delta + i t_0`$ yields simultaneously $`H_2 = 2(t_1^2 - t_0^2 + \delta^2)^2 - 24 t_0^2 \delta^2`$ and:
   <br>$`\displaystyle \det H_3 = -16 t_0^2 \delta^2 \Bigl((t_1^2 - t_0^2 + \delta^2)^2 + 4 t_0^2 \delta^2\Bigr)^2 \le 0, \qquad 0 \le \det H_3 \iff \delta = 0 \quad (t_0 \ne 0).`$
   Whenever $`(t_1^2 - t_0^2 + \delta^2)^2 > 12 t_0^2 \delta^2`$ ($`t_0, \delta \ne 0`$), **the exact same spectral gap that masks $`H_2 > 0`$ simultaneously amplifies $`\det H_3 < 0`$ quadratically** (`hankel_2x2_masked_while_3x3_violated`).

3. **Explicit Negative-Energy Witness, Parity Sign Law $`(-1)^p`$ & North-Pole Preconditioning (`Modules 6–9`):**
   We construct the explicit witness $`v = (-(t_0^2-\delta^2), 1)`$ attaining $`v^T H_2 v = -8 t_0^2 \delta^2 < 0`$, prove why two off-line pairs cancel signs in a single even-order determinant ($`(-1)^2 = +1`$, demonstrating why the full Sylvester–Hamburger cone $`\det H_k \ge 0`$ for all $`k \ge 1`$ is required), and verify three progressive North-Pole spectral preconditioning layers (Jacobi 2×2, Gershgorin 3×3, and exact lower-triangular Cholesky band).

---

## 2. Module Architecture (12 Lean 4 Modules, `0 sorry`)

| # | Module (`lean_project/PastFutureAlgebra/`) | Core Formalized Result |
| :-: | :--- | :--- |
| 1 | <code>Past<wbr>Future<wbr>Pair<wbr>Exclusion<wbr>Algebra<wbr>.lean</code> | Functional symmetry vs. hyperbolic norm vs. Euclidean rigidity ($`\cosh^2 + \sinh^2 = 1 \iff \delta = 0`$) |
| 2 | <code>Past<wbr>Future<wbr>Complete<wbr>Algebra<wbr>.lean</code> | Cayley–Poincaré–Clifford energy identity $`E = (F^2+P^2)/2 = (1+u^2)/(1-u^2)`$ |
| 3 | <code>Turan<wbr>Jensen<wbr>Hankel<wbr>Bridge<wbr>.lean</code> | Light-cone conservation $`P\cdot F = 1`$, AM–GM rigidity, Turán–Jensen degree 2 & 3, 2×2/3×3 Cauchy–Binet |
| 4 | <code>Higher<wbr>Order<wbr>Past<wbr>Future<wbr>Invariants<wbr>.lean</code> | $`SO^+(1,1)`$ boost group, degree-12 $`\det H_3 = w_1 w_2 w_3 V^2`$, $`\Delta_4(H_4) = 27648`$, Sylvester 3×3 |
| 5 | <code>Offline<wbr>Hankel<wbr>Violation<wbr>Law<wbr>.lean</code> | Exact $`H_2 = -16 t_0^2 \delta^2`$ and **Unmaskable 3×3 Violation** $`\det H_3 \ge 0 \iff \delta = 0`$ |
| 6 | <code>General<wbr>Parity<wbr>Hankel<wbr>Exclusion<wbr>.lean</code> | Explicit negative-energy witness $`v^T H_2 v = -8 t_0^2 \delta^2 < 0`$ and parity sign law $`(-1)^2 = +1`$ |
| 7 | <code>North<wbr>Pole<wbr>Preconditioner<wbr>Theorems<wbr>.lean</code> | 2×2 Jacobi margin and Schur–Cholesky PSD congruence |
| 8 | <code>North<wbr>Pole<wbr>Gershgorin<wbr>Margin<wbr>.lean</code> | 3×3 uniform Gershgorin spectral margin |
| 9 | <code>North<wbr>Pole<wbr>Triangular<wbr>Cholesky<wbr>Band<wbr>.lean</code> | 3×3 exact lower-triangular Cholesky diagonalization (zero off-diagonal coupling) |
| 10 | <code>Hankel<wbr>Masking<wbr>Vs<wbr>Amplification<wbr>.lean</code> | **2×2 Masking vs. 3×3 Amplification Theorem** ($`H_2 > 0 \land \det H_3 < 0`$) & Cayley hyperbolic addition law |
| 11 | <code>Master<wbr>Past<wbr>Future<wbr>Synthesis<wbr>.lean</code> | Synthesis theorem (`past_future_hankel_synthesis`) + `#print axioms` audit |
| 12 | <code>Arbitrary<wbr>Real<wbr>Spectrum<wbr>Hankel<wbr>Exclusion<wbr>.lean</code> | **Complete `(N, M)` Multi-Pair Exclusion (`∀ N M : ℕ`)**: $`G_{00}G_{11}-G_{01}^2 = -4(\mathrm{Im}\,z_0)^2\vert\alpha_0\vert^2\vert R_{N,M}(z_0)\vert^4 < 0`$ & witness $`\langle Q, Q\rangle_\mu < 0`$ |

---

## 3. Numerical Verification on Real Riemann $`\xi(s)`$ Moments

Running `python3 scripts/verify_xi_turan_hankel_moments.py` evaluates the exact Pólya–Jensen kernel $`\Phi(u) = \sum_{k=1}^\infty (2\pi^2 k^4 e^{9u/2} - 3\pi k^2 e^{5u/2}) e^{-\pi k^2 e^{2u}}`$ in pure Python stdlib and confirms:
- Strict Turán positivity ($`\gamma_{n+1}^2 / (\gamma_n \gamma_{n+2}) > 1`$) and strict Newton–Turán ratios ($`\gamma_{n+1}\gamma_{n+2} / (\gamma_n \gamma_{n+3}) > 1`$) for $`n = 0 \dots 11`$.
- Strict 2×2 & 3×3 Hankel positivity ($`\det H_2(n) > 0`$, $`\det H_3(n) > 0`$) and cubic Jensen discriminant $`\Delta_3(J^{3,n}) > 0`$ for $`n = 0 \dots 9`$.

---

## 4. Connection to the Unified Dipolar Series & Formal Scope

The hyperbolic Cayley–Poincaré asymmetry $`u = \tanh(\delta t) \in (-1, 1)`$ is the exact real-axis hyperbolic counterpart of the complex **Cayley–Möbius scattering map** $`S_\varepsilon(x) = \frac{x - i\varepsilon}{x + i\varepsilon}`$ ($`\vert S_\varepsilon(x)\vert^2 = 1`$) and **Herglotz–Nevanlinna / Sokhotski–Plemelj resolvent positivity** ($`\mathrm{Im}((x - i\varepsilon)^{-1}) = \frac{\varepsilon}{x^2+\varepsilon^2} > 0`$) verified in [`dipolar-singularity-resolution`](https://github.com/airoman/dipolar-singularity-resolution) (`16` modules), while our `2×2` Masking vs. `3×3` Amplification Hankel Theorem directly extends the Pólya–Jensen moment integral $`\xi(s) = 2\int_0^\infty \Phi(u)\cosh((s-1/2)u)\,du`$ (Jensen 1913, Pólya 1927, Csordas–Norfolk–Varga 1986) formalized in `Module #6` (`PastFutureXiKernel.lean`) of [`riemann-dipolar-geometry`](https://github.com/airoman/riemann-dipolar-geometry) (`42` modules, DOI `10.5281/zenodo.24556170`), alongside [`dipolar-geometry`](https://github.com/airoman/dipolar-geometry) (`10` modules) and [`double-slit-phase-geometry`](https://github.com/airoman/double-slit-phase-geometry) (`9` modules).

> **Formal Scope:** All 12 Lean 4 modules unconditionally verify exact algebraic, spectral, and arbitrary-`N` / finite-order Hankel/Turán moment-determinant theorems (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`). Establishing $`\det H_k(\xi) > 0`$ for all $`k \to \infty`$ on the Riemann $`\xi`$ function remains an open global analytic problem outside the scope of these algebraic modules.

---

## 5. References

1. **Riemann, B.** (1859). "Über die Anzahl der Primzahlen unter einer gegebenen Grösse." *Monatsberichte der Berliner Akademie*, 671–680.
2. **Jensen, J. L. W. V.** (1913). "Recherches sur la théorie des équations." *Acta Mathematica*, 36, 181–195.
3. **Hamburger, H.** (1920). "Über eine Erweiterung des Stieltjesschen Momentenproblems." *Mathematische Annalen*, 81, 235–319.
4. **Pólya, G.** (1927). "Über die algebraisch-funktionentheoretischen Untersuchungen von J. L. W. V. Jensen." *Kgl. Danske Vid. Selskab.*, 7(17), 3–33.
5. **Turán, P.** (1950). "On the zeros of the polynomials of Legendre." *Časopis pro pěstování matematiky a fysiky*, 75, 113–122.
6. **Csordas, G., Norfolk, T. S. & Varga, R. S.** (1986). "The Riemann hypothesis and the Turán inequalities." *Trans. Amer. Math. Soc.*, 296(2), 521–541.
7. **Griffin, M., Ono, K., Rolen, L. & Zagier, D.** (2019). "Jensen polynomials for the Riemann zeta function and other sequences." *PNAS*, 116(23), 11103–11110.
8. **de Moura, L. & Ullrich, S.** (2021). "The Lean 4 Theorem Prover and Programming Language." *CADE 28*, LNCS 12699, Springer, 625–635.
9. **Ramírez Tamayo, M. M.** (2026). *Riemann Dipolar Geometry: Stereographic North-Pole Compactification on $`S^3`$ and Clifford Torus Phase Dynamics*. Zenodo, DOI: [`10.5281/zenodo.24556170`](https://doi.org/10.5281/zenodo.24556170).
