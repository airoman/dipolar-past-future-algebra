import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Module 12: Arbitrary-`N` Real-Spectrum Hankel Unmaskability Theorem (`∀ N : ℕ`)

Upgrades the finite `1`-real-mode (`3 × 3`) Hankel masking/violation results of Modules 5 and 10
to an **unbounded arbitrary-`N` real-spectrum theorem** (`∀ N : ℕ` real on-line modes
`λ_0, ..., λ_{N-1} ∈ ℝ` with arbitrary real weights `w_0, ..., w_{N-1} ∈ ℝ`):

1. **Polynomial Hankel Moment Functional (`polyMoment` & `hybridMoment`):**
   For any `N : ℕ` real spectral atoms `(w_r, λ_r)` and one off-line conjugate pair
   `(z, conj z)` with `z ∈ ℂ`, the `k`-th hybrid moment is
   `μ_k = (∑_{r : Fin N} w_r * λ_r^k) + 2 * Re(z^k)`,
   and we prove `polyMoment_monomial`: `polyMoment w lam z (X^k) = hybridMoment w lam z k`!

2. **Exact Real-Spectrum Annihilation (`nodalPoly`):**
   Defining the nodal polynomial `P_N(X) = ∏_{r : Fin N} (X - λ_r) ∈ ℝ[X]`, every real atom
   `λ_r` is a root of `P_N`, so on the `2D` subspace spanned by `Q_0 = P_N` and `Q_1 = X * P_N`,
   ALL `N` real spectral modes vanish identically—regardless of how large `N` or `w_r` are!

3. **Arbitrary-`N` Unmaskable Indefinite 2×2 Gram Determinant (`arbitrary_N_real_modes_hankel_unmaskable_exclusion`):**
   Restricted to `span{P_N, X * P_N}`, the `2 × 2` Hankel Gram matrix `(G_{ab})_{a,b ∈ {0,1}}` has
   exact closed-form determinant:
   `G_{00} * G_{11} - G_{01}^2 = -4 * (Im z)^2 * (Complex.normSq (P_N(z)))^2 < 0`
   whenever `Im z ≠ 0`, and constructs an explicit real polynomial `Q ∈ ℝ[X]` of degree `≤ N + 1`
   achieving strictly negative Hankel quadratic form `hankelBilinear w lam z Q Q < 0`!
-/

set_option autoImplicit false

namespace PastFutureAlgebra

open scoped BigOperators
open Polynomial

/-- Hybrid `k`-th moment of `N` real spectral atoms `(w_r, λ_r)` plus one off-line conjugate pair `(z, conj z)`. -/
def hybridMoment {N : ℕ} (w lam : Fin N → ℝ) (z : ℂ) (k : ℕ) : ℝ :=
  (∑ r : Fin N, w r * (lam r) ^ k) + 2 * (z ^ k).re

/-- Complex evaluation `S(z)` of a real polynomial `S ∈ ℝ[X]` at `z ∈ ℂ`. -/
noncomputable def evalRealPolyC (S : ℝ[X]) (z : ℂ) : ℂ :=
  Polynomial.aeval z S

/-- Linear moment functional `L_μ(S) = (∑_{r : Fin N} w_r * S(λ_r)) + 2 * Re(S(z))` on `ℝ[X]`. -/
noncomputable def polyMoment {N : ℕ} (w lam : Fin N → ℝ) (z : ℂ) (S : ℝ[X]) : ℝ :=
  (∑ r : Fin N, w r * S.eval (lam r)) + 2 * (evalRealPolyC S z).re

/-- Exact monomial consistency: on `S = X^k`, `polyMoment` equals `hybridMoment w lam z k` identically. -/
theorem polyMoment_monomial {N : ℕ} (w lam : Fin N → ℝ) (z : ℂ) (k : ℕ) :
    polyMoment w lam z (Polynomial.X ^ k) = hybridMoment w lam z k := by
  unfold polyMoment hybridMoment evalRealPolyC
  simp

/-- Hankel bilinear form `B_μ(Q, R) = L_μ(Q * R)` on `ℝ[X]`. -/
noncomputable def hankelBilinear {N : ℕ} (w lam : Fin N → ℝ) (z : ℂ) (Q R : ℝ[X]) : ℝ :=
  polyMoment w lam z (Q * R)

/-- Nodal polynomial `P_N(X) = ∏_{r : Fin N} (X - C(λ_r)) ∈ ℝ[X]` annihilating all `N` real atoms. -/
noncomputable def nodalPoly {N : ℕ} (lam : Fin N → ℝ) : ℝ[X] :=
  ∏ r : Fin N, (Polynomial.X - Polynomial.C (lam r))

theorem nodalPoly_eval_atom_zero {N : ℕ} (lam : Fin N → ℝ) (r : Fin N) :
    (nodalPoly lam).eval (lam r) = 0 := by
  unfold nodalPoly
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  simp

theorem evalRealPolyC_nodalPoly_ne_zero {N : ℕ} (lam : Fin N → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    evalRealPolyC (nodalPoly lam) z ≠ 0 := by
  unfold nodalPoly evalRealPolyC
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro r _
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
     Complex.real_smul, mul_one]
  intro hsub
  have him : (z - (lam r : ℂ)).im = 0 := by rw [hsub]; simp
  simp at him
  exact hz him

/-- On `Q_0 = P_N` and `Q_1 = X * P_N`, all `N` real spectral modes vanish identically in `B_μ`. -/
theorem hankelBilinear_on_nodal_subspace {N : ℕ} (w lam : Fin N → ℝ) (z : ℂ) :
    let P := nodalPoly lam
    let XP := Polynomial.X * P
    let Pz := evalRealPolyC P z
    hankelBilinear w lam z P P = 2 * (Pz ^ 2).re ∧
    hankelBilinear w lam z P XP = 2 * (z * Pz ^ 2).re ∧
    hankelBilinear w lam z XP XP = 2 * (z ^ 2 * Pz ^ 2).re := by
  intro P XP Pz
  have hzero : ∀ r : Fin N, P.eval (lam r) = 0 := nodalPoly_eval_atom_zero lam
  have hkill0 : ∑ r : Fin N, w r * (P * P).eval (lam r) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    rw [Polynomial.eval_mul, hzero r, mul_zero, mul_zero]
  have hkill1 : ∑ r : Fin N, w r * (P * XP).eval (lam r) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    dsimp [XP]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hzero r, mul_zero, mul_zero, mul_zero]
  have hkill2 : ∑ r : Fin N, w r * (XP * XP).eval (lam r) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    dsimp [XP]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hzero r, mul_zero, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold hankelBilinear polyMoment
    rw [hkill0, zero_add]
    unfold Pz evalRealPolyC
    rw [map_mul, sq]
  · unfold hankelBilinear polyMoment
    rw [hkill1, zero_add]
    unfold Pz XP evalRealPolyC
    simp [map_mul, sq, mul_left_comm, mul_comm]
  · unfold hankelBilinear polyMoment
    rw [hkill2, zero_add]
    unfold Pz XP evalRealPolyC
    simp [map_mul, sq]
    ring_nf

/-- Bilinear expansion of `hankelBilinear` on any linear combination `c₀ • P_N + c₁ • (X * P_N)`. -/
private theorem hankelBilinear_linear_comb {N : ℕ} (w lam : Fin N → ℝ) (z : ℂ) (c0 c1 : ℝ) :
    let P := nodalPoly lam
    let XP := Polynomial.X * P
    let Q := Polynomial.C c0 * P + Polynomial.C c1 * XP
    hankelBilinear w lam z Q Q =
      c0 ^ 2 * hankelBilinear w lam z P P +
      2 * c0 * c1 * hankelBilinear w lam z P XP +
      c1 ^ 2 * hankelBilinear w lam z XP XP := by
  intro P XP Q
  have ⟨h00, h01, h11⟩ := hankelBilinear_on_nodal_subspace w lam z
  have hzero : ∀ r : Fin N, P.eval (lam r) = 0 := nodalPoly_eval_atom_zero lam
  have hkillQ : ∑ r : Fin N, w r * (Q * Q).eval (lam r) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    have hQr : Q.eval (lam r) = 0 := by
      dsimp [Q, XP]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
          hzero r]
      ring
    rw [Polynomial.eval_mul, hQr, mul_zero, mul_zero]
  change polyMoment w lam z (Q * Q) =
    c0 ^ 2 * hankelBilinear w lam z (nodalPoly lam) (nodalPoly lam) +
    2 * c0 * c1 * hankelBilinear w lam z (nodalPoly lam) (Polynomial.X * nodalPoly lam) +
    c1 ^ 2 * hankelBilinear w lam z (Polynomial.X * nodalPoly lam) (Polynomial.X * nodalPoly lam)
  rw [h00, h01, h11]
  unfold polyMoment
  rw [hkillQ, zero_add]
  dsimp [Q, XP, P]
  unfold evalRealPolyC
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  set Pz := (Polynomial.aeval z) (nodalPoly lam)
  simp [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Arbitrary-`N` Real-Spectrum Hankel Unmaskability Theorem (`∀ N : ℕ`):**
    For ANY number `N : ℕ` of real spectral atoms `(w_r, λ_r)` (with completely arbitrary weights `w_r ∈ ℝ`)
    and ANY off-line conjugate pair `(z, conj z)` with `z.im ≠ 0`:
    1. Exact `2 × 2` Gram determinant identity on `span{P_N, X * P_N}`:
       `G00 * G11 - G01^2 = -4 * z.im^2 * (Complex.normSq (P_N(z)))^2 < 0`.
    2. **Universal Exclusion of Positive Semidefiniteness:** There exists an explicit real polynomial
       `Q ∈ ℝ[X]` (`Q ∈ span{P_N, X * P_N}`, degree `≤ N + 1`) such that `hankelBilinear w lam z Q Q < 0`! -/
theorem arbitrary_N_real_modes_hankel_unmaskable_exclusion
    {N : ℕ} (w lam : Fin N → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    let P := nodalPoly lam
    let XP := Polynomial.X * P
    let Pz := evalRealPolyC P z
    let G00 := hankelBilinear w lam z P P
    let G01 := hankelBilinear w lam z P XP
    let G11 := hankelBilinear w lam z XP XP
    (G00 * G11 - G01 ^ 2 = -4 * z.im ^ 2 * (Complex.normSq Pz) ^ 2) ∧
    (G00 * G11 - G01 ^ 2 < 0) ∧
    (∃ Q : ℝ[X], hankelBilinear w lam z Q Q < 0) := by
  intro P XP Pz G00 G01 G11
  have ⟨h00, h01, h11⟩ := hankelBilinear_on_nodal_subspace w lam z
  have hPz_ne : Pz ≠ 0 := evalRealPolyC_nodalPoly_ne_zero lam hz
  have hPz_pos : 0 < Complex.normSq Pz := Complex.normSq_pos.mpr hPz_ne
  have hzim_pos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
  have hdet_eq : G00 * G11 - G01 ^ 2 = -4 * z.im ^ 2 * (Complex.normSq Pz) ^ 2 := by
    dsimp [G00, G01, G11]
    rw [h00, h01, h11, Complex.normSq_apply]
    simp [sq, Complex.mul_re, Complex.mul_im]
    ring
  have hdet_neg : G00 * G11 - G01 ^ 2 < 0 := by
    rw [hdet_eq]
    have hpos : 0 < 4 * z.im ^ 2 * (Complex.normSq Pz) ^ 2 := by positivity
    linarith
  refine ⟨hdet_eq, hdet_neg, ?_⟩
  rcases lt_trichotomy G00 0 with hneg | hzero | hpos
  · exact ⟨P, hneg⟩
  · have hG01_ne : G01 ≠ 0 := by
      intro h0
      rw [hzero, h0] at hdet_neg
      norm_num at hdet_neg
    let c0 : ℝ := -(G11 + 1) / (2 * G01)
    use Polynomial.C c0 * P + Polynomial.C 1 * XP
    have hlin := hankelBilinear_linear_comb w lam z c0 1
    dsimp at hlin
    change hankelBilinear w lam z (Polynomial.C c0 * P + Polynomial.C 1 * XP)
      (Polynomial.C c0 * P + Polynomial.C 1 * XP) < 0
    rw [hlin]
    change c0 ^ 2 * G00 + 2 * c0 * 1 * G01 + 1 ^ 2 * G11 < 0
    rw [hzero]
    have h2G : 2 * G01 ≠ 0 := mul_ne_zero two_ne_zero hG01_ne
    have hval : c0 ^ 2 * 0 + 2 * c0 * 1 * G01 + 1 ^ 2 * G11 = -1 := by
      dsimp [c0]
      field_simp [h2G]
      ring
    linarith
  · use Polynomial.C (-G01) * P + Polynomial.C G00 * XP
    have hlin := hankelBilinear_linear_comb w lam z (-G01) G00
    dsimp at hlin
    change hankelBilinear w lam z (Polynomial.C (-G01) * P + Polynomial.C G00 * XP)
      (Polynomial.C (-G01) * P + Polynomial.C G00 * XP) < 0
    rw [hlin]
    change (-G01) ^ 2 * G00 + 2 * (-G01) * G00 * G01 + G00 ^ 2 * G11 < 0
    have hfactor : (-G01) ^ 2 * G00 + 2 * (-G01) * G00 * G01 + G00 ^ 2 * G11 =
        G00 * (G00 * G11 - G01 ^ 2) := by ring
    rw [hfactor]
    exact mul_neg_of_pos_of_neg hpos hdet_neg

/-! ### Complete `(N, M)` Multi-Pair Parity-Defeating Hamburger Exclusion Theorem (`∀ N M : ℕ`) -/

/-- Quadratic real polynomial `(X - Re w)² + (Im w)² ∈ ℝ[X]` annihilating a conjugate pair `(w, star w)`. -/
noncomputable def conjPairQuad (w : ℂ) : ℝ[X] :=
  (Polynomial.X - Polynomial.C w.re) ^ 2 + Polynomial.C (w.im ^ 2)

theorem evalRealPolyC_conjPairQuad_eq (w z : ℂ) :
    evalRealPolyC (conjPairQuad w) z = (z - w) * (z - star w) := by
  unfold conjPairQuad evalRealPolyC
  simp only [map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, sq] <;>
    ring

/-- Full `(N, M)` real annihilator `R_{N,M}(X) = P_N(X) * ∏_{j : Fin M} ((X - Re ζ_j)² + (Im ζ_j)²) ∈ ℝ[X]`
    killing all `N` real atoms `λ_r` AND all `M` background conjugate pairs `(ζ_j, star ζ_j)`. -/
noncomputable def multiPairAnnihilator {N M : ℕ} (lam : Fin N → ℝ) (ζ : Fin M → ℂ) : ℝ[X] :=
  nodalPoly lam * ∏ j : Fin M, conjPairQuad (ζ j)

/-- General `(N, M)` polynomial moment functional combining `N` real atoms `(w_r, λ_r)`,
    `M` background off-axis conjugate pairs `(α_j, ζ_j)`, and target pair `(α₀, z₀)`. -/
noncomputable def multiPairPolyMoment {N M : ℕ}
    (w lam : Fin N → ℝ) (α ζ : Fin M → ℂ) (α₀ z₀ : ℂ) (S : ℝ[X]) : ℝ :=
  (∑ r : Fin N, w r * S.eval (lam r)) +
  (∑ j : Fin M, 2 * (α j * evalRealPolyC S (ζ j)).re) +
  2 * (α₀ * evalRealPolyC S z₀).re

/-- General `(N, M)` Hankel bilinear form `B_{N,M}(Q, T) = multiPairPolyMoment ... (Q * T)`. -/
noncomputable def multiPairHankelBilinear {N M : ℕ}
    (w lam : Fin N → ℝ) (α ζ : Fin M → ℂ) (α₀ z₀ : ℂ) (Q T : ℝ[X]) : ℝ :=
  multiPairPolyMoment w lam α ζ α₀ z₀ (Q * T)

theorem multiPairAnnihilator_kills_background {N M : ℕ} (lam : Fin N → ℝ) (ζ : Fin M → ℂ) :
    (∀ r : Fin N, (multiPairAnnihilator lam ζ).eval (lam r) = 0) ∧
    (∀ j : Fin M, evalRealPolyC (multiPairAnnihilator lam ζ) (ζ j) = 0) := by
  refine ⟨?_, ?_⟩
  · intro r
    unfold multiPairAnnihilator
    rw [Polynomial.eval_mul, nodalPoly_eval_atom_zero lam r, zero_mul]
  · intro j
    unfold multiPairAnnihilator evalRealPolyC
    rw [map_mul, map_prod]
    have hj0 : (Polynomial.aeval (ζ j)) (conjPairQuad (ζ j)) = 0 := by
      have h := evalRealPolyC_conjPairQuad_eq (ζ j) (ζ j)
      unfold evalRealPolyC at h
      rw [h, sub_self, zero_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, mul_zero]

theorem evalRealPolyC_multiPairAnnihilator_ne_zero {N M : ℕ}
    (lam : Fin N → ℝ) (ζ : Fin M → ℂ) {z₀ : ℂ}
    (hz₀ : z₀.im ≠ 0) (hdist : ∀ j : Fin M, z₀ ≠ ζ j ∧ z₀ ≠ star (ζ j)) :
    evalRealPolyC (multiPairAnnihilator lam ζ) z₀ ≠ 0 := by
  unfold multiPairAnnihilator evalRealPolyC
  rw [map_mul]
  apply mul_ne_zero
  · exact evalRealPolyC_nodalPoly_ne_zero lam hz₀
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro j _
    have hfac := evalRealPolyC_conjPairQuad_eq (ζ j) z₀
    unfold evalRealPolyC at hfac
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr (hdist j).1) (sub_ne_zero.mpr (hdist j).2)

private theorem multiPairHankelBilinear_on_subspace {N M : ℕ}
    (w lam : Fin N → ℝ) (α ζ : Fin M → ℂ) (α₀ z₀ : ℂ) :
    let R := multiPairAnnihilator lam ζ
    let XR := Polynomial.X * R
    let Rz := evalRealPolyC R z₀
    multiPairHankelBilinear w lam α ζ α₀ z₀ R R = 2 * (α₀ * Rz ^ 2).re ∧
    multiPairHankelBilinear w lam α ζ α₀ z₀ R XR = 2 * (α₀ * z₀ * Rz ^ 2).re ∧
    multiPairHankelBilinear w lam α ζ α₀ z₀ XR XR = 2 * (α₀ * z₀ ^ 2 * Rz ^ 2).re := by
  intro R XR Rz
  have ⟨hreal, hcomp⟩ := multiPairAnnihilator_kills_background lam ζ
  have hkill_poly : ∀ S : ℝ[X],
      multiPairPolyMoment w lam α ζ α₀ z₀ (R * S) =
        2 * (α₀ * evalRealPolyC (R * S) z₀).re := by
    intro S
    unfold multiPairPolyMoment
    have hr0 : (∑ r : Fin N, w r * (R * S).eval (lam r)) = 0 := by
      apply Finset.sum_eq_zero; intro r _
      dsimp [R]; rw [Polynomial.eval_mul, hreal r, zero_mul, mul_zero]
    have hc0 : (∑ j : Fin M, 2 * (α j * evalRealPolyC (R * S) (ζ j)).re) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      dsimp [R]; unfold evalRealPolyC at hcomp ⊢
      rw [map_mul, hcomp j, zero_mul, mul_zero, Complex.zero_re, mul_zero]
    rw [hr0, hc0, zero_add, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · unfold multiPairHankelBilinear
    rw [hkill_poly R]
    dsimp [Rz]; unfold evalRealPolyC; rw [map_mul, sq]
  · unfold multiPairHankelBilinear
    rw [hkill_poly XR]
    dsimp [Rz, XR]; unfold evalRealPolyC
    simp [map_mul, sq, mul_assoc, mul_left_comm, mul_comm]
  · unfold multiPairHankelBilinear
    have heq : XR * XR = R * (Polynomial.X ^ 2 * R) := by dsimp [XR]; ring
    rw [heq, hkill_poly (Polynomial.X ^ 2 * R)]
    dsimp [Rz]; unfold evalRealPolyC
    simp [map_mul, sq]
    ring_nf

private theorem multiPairHankelBilinear_linear_comb {N M : ℕ}
    (w lam : Fin N → ℝ) (α ζ : Fin M → ℂ) (α₀ z₀ : ℂ) (c0 c1 : ℝ) :
    let R := multiPairAnnihilator lam ζ
    let XR := Polynomial.X * R
    let Q := Polynomial.C c0 * R + Polynomial.C c1 * XR
    multiPairHankelBilinear w lam α ζ α₀ z₀ Q Q =
      c0 ^ 2 * multiPairHankelBilinear w lam α ζ α₀ z₀ R R +
      2 * c0 * c1 * multiPairHankelBilinear w lam α ζ α₀ z₀ R XR +
      c1 ^ 2 * multiPairHankelBilinear w lam α ζ α₀ z₀ XR XR := by
  intro R XR Q
  have ⟨h00, h01, h11⟩ := multiPairHankelBilinear_on_subspace w lam α ζ α₀ z₀
  have ⟨hreal, hcomp⟩ := multiPairAnnihilator_kills_background lam ζ
  have hQ_fac : Q * Q = R * (Polynomial.C (c0 ^ 2) * R +
      Polynomial.C (2 * c0 * c1) * XR + Polynomial.C (c1 ^ 2) * (Polynomial.X ^ 2 * R)) := by
    dsimp [Q, XR]
    simp only [C_mul, C_pow, map_ofNat]
    ring
  change multiPairPolyMoment w lam α ζ α₀ z₀ (Q * Q) =
    c0 ^ 2 * multiPairHankelBilinear w lam α ζ α₀ z₀ (multiPairAnnihilator lam ζ) (multiPairAnnihilator lam ζ) +
    2 * c0 * c1 * multiPairHankelBilinear w lam α ζ α₀ z₀ (multiPairAnnihilator lam ζ)
      (Polynomial.X * multiPairAnnihilator lam ζ) +
    c1 ^ 2 * multiPairHankelBilinear w lam α ζ α₀ z₀ (Polynomial.X * multiPairAnnihilator lam ζ)
      (Polynomial.X * multiPairAnnihilator lam ζ)
  rw [h00, h01, h11]
  unfold multiPairPolyMoment
  have hr0 : (∑ r : Fin N, w r * (Q * Q).eval (lam r)) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    rw [hQ_fac, Polynomial.eval_mul]; dsimp [R]; rw [hreal r, zero_mul, mul_zero]
  have hc0 : (∑ j : Fin M, 2 * (α j * evalRealPolyC (Q * Q) (ζ j)).re) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [hQ_fac]; dsimp [R]; unfold evalRealPolyC at hcomp ⊢
    rw [map_mul, hcomp j, zero_mul, mul_zero, Complex.zero_re, mul_zero]
  rw [hr0, hc0, zero_add, zero_add]
  dsimp [Q, XR, R]
  unfold evalRealPolyC
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  set Rz := (Polynomial.aeval z₀) (multiPairAnnihilator lam ζ)
  simp [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Complete `(N, M)` Multi-Pair Parity-Defeating Hamburger Exclusion Theorem (`∀ N M : ℕ`):**
    Resolves multi-pair `(-1)^p` parity sign cancellation completely across the entire finite atomic
    complex plane: for ANY `N : ℕ` real atoms `(w_r, λ_r)`, ANY `M : ℕ` distinct off-axis conjugate
    pairs `(α_j, ζ_j)` (`z₀ ≠ ζ_j`, `z₀ ≠ conj ζ_j`, arbitrary complex weights `α_j ∈ ℂ`), and ANY
    target off-axis pair `(α₀, z₀)` with `z₀.im ≠ 0` and nonzero complex residue `α₀ ≠ 0`:
    1. On `span{R_{N,M}, X * R_{N,M}}`, the `2 × 2` Hankel Gram determinant is strictly negative:
       `G00 * G11 - G01^2 = -4 * z₀.im^2 * Complex.normSq α₀ * (Complex.normSq (R_{N,M}(z₀)))^2 < 0`.
    2. There exists an explicit real polynomial `Q ∈ ℝ[X]` (degree `≤ N + 2M + 1`) with strictly
       negative Hankel quadratic form `multiPairHankelBilinear w lam α ζ α₀ z₀ Q Q < 0`! -/
theorem arbitrary_N_real_M_offline_hankel_exclusion
    {N M : ℕ} (w lam : Fin N → ℝ) (α ζ : Fin M → ℂ)
    {α₀ z₀ : ℂ} (hα₀ : α₀ ≠ 0) (hz₀ : z₀.im ≠ 0)
    (hdist : ∀ j : Fin M, z₀ ≠ ζ j ∧ z₀ ≠ star (ζ j)) :
    let R := multiPairAnnihilator lam ζ
    let XR := Polynomial.X * R
    let Rz := evalRealPolyC R z₀
    let G00 := multiPairHankelBilinear w lam α ζ α₀ z₀ R R
    let G01 := multiPairHankelBilinear w lam α ζ α₀ z₀ R XR
    let G11 := multiPairHankelBilinear w lam α ζ α₀ z₀ XR XR
    (G00 * G11 - G01 ^ 2 =
      -4 * z₀.im ^ 2 * Complex.normSq α₀ * (Complex.normSq Rz) ^ 2) ∧
    (G00 * G11 - G01 ^ 2 < 0) ∧
    (∃ Q : ℝ[X], multiPairHankelBilinear w lam α ζ α₀ z₀ Q Q < 0) := by
  intro R XR Rz G00 G01 G11
  have ⟨h00, h01, h11⟩ := multiPairHankelBilinear_on_subspace w lam α ζ α₀ z₀
  have hRz_ne : Rz ≠ 0 := evalRealPolyC_multiPairAnnihilator_ne_zero lam ζ hz₀ hdist
  have hRz_pos : 0 < Complex.normSq Rz := Complex.normSq_pos.mpr hRz_ne
  have hα₀_pos : 0 < Complex.normSq α₀ := Complex.normSq_pos.mpr hα₀
  have hzim_pos : 0 < z₀.im ^ 2 := sq_pos_of_ne_zero hz₀
  have hdet_eq : G00 * G11 - G01 ^ 2 =
      -4 * z₀.im ^ 2 * Complex.normSq α₀ * (Complex.normSq Rz) ^ 2 := by
    dsimp [G00, G01, G11]
    rw [h00, h01, h11, Complex.normSq_apply, Complex.normSq_apply]
    simp [sq, Complex.mul_re, Complex.mul_im]
    ring
  have hdet_neg : G00 * G11 - G01 ^ 2 < 0 := by
    rw [hdet_eq]
    have hpos : 0 < 4 * z₀.im ^ 2 * Complex.normSq α₀ * (Complex.normSq Rz) ^ 2 := by positivity
    linarith
  refine ⟨hdet_eq, hdet_neg, ?_⟩
  rcases lt_trichotomy G00 0 with hneg | hzero | hpos
  · exact ⟨R, hneg⟩
  · have hG01_ne : G01 ≠ 0 := by
      intro h0
      rw [hzero, h0] at hdet_neg
      norm_num at hdet_neg
    let c0 : ℝ := -(G11 + 1) / (2 * G01)
    use Polynomial.C c0 * R + Polynomial.C 1 * XR
    have hlin := multiPairHankelBilinear_linear_comb w lam α ζ α₀ z₀ c0 1
    dsimp at hlin
    change multiPairHankelBilinear w lam α ζ α₀ z₀ (Polynomial.C c0 * R + Polynomial.C 1 * XR)
      (Polynomial.C c0 * R + Polynomial.C 1 * XR) < 0
    rw [hlin]
    change c0 ^ 2 * G00 + 2 * c0 * 1 * G01 + 1 ^ 2 * G11 < 0
    rw [hzero]
    have h2G : 2 * G01 ≠ 0 := mul_ne_zero two_ne_zero hG01_ne
    have hval : c0 ^ 2 * 0 + 2 * c0 * 1 * G01 + 1 ^ 2 * G11 = -1 := by
      dsimp [c0]
      field_simp [h2G]
      ring
    linarith
  · use Polynomial.C (-G01) * R + Polynomial.C G00 * XR
    have hlin := multiPairHankelBilinear_linear_comb w lam α ζ α₀ z₀ (-G01) G00
    dsimp at hlin
    change multiPairHankelBilinear w lam α ζ α₀ z₀
      (Polynomial.C (-G01) * R + Polynomial.C G00 * XR)
      (Polynomial.C (-G01) * R + Polynomial.C G00 * XR) < 0
    rw [hlin]
    change (-G01) ^ 2 * G00 + 2 * (-G01) * G00 * G01 + G00 ^ 2 * G11 < 0
    have hfactor : (-G01) ^ 2 * G00 + 2 * (-G01) * G00 * G01 + G00 ^ 2 * G11 =
        G00 * (G00 * G11 - G01 ^ 2) := by ring
    rw [hfactor]
    exact mul_neg_of_pos_of_neg hpos hdet_neg

end PastFutureAlgebra
