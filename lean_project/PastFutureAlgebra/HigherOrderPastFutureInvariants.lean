import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 4: Higher-Order Boost Composition, 3×3 Hankel & Sylvester Invariants

Formalizes `SO⁺(1,1)` boost composition laws, the degree-12 3×3 Hankel Vandermonde
identity, degree-4 Hermite discriminant positivity, Newton–Turán log-concavity,
and the 3×3 Sylvester quadratic-form criterion.
-/

namespace PastFutureAlgebra

/-- Real component of SO^+(1,1) split-complex boost composition: cosh(a)cosh(b) + sinh(a)sinh(b) = cosh(a+b). -/
theorem split_complex_boost_real_composition (a b : ℝ) :
    Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b = Real.cosh (a + b) := by
  rw [Real.cosh_add]

/-- Hyperbolic (j) component of SO^+(1,1) boost composition: sinh(a)cosh(b) + cosh(a)sinh(b) = sinh(a+b). -/
theorem split_complex_boost_hyp_composition (a b : ℝ) :
    Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b = Real.sinh (a + b) := by
  rw [Real.sinh_add]

/-- The hyperbolic Casimir norm of a composed split-complex boost is identically 1. -/
theorem split_complex_boost_product_casimir_invariant (a b : ℝ) :
    (Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b) ^ 2 - (Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b) ^ 2 = 1 := by
  rw [← Real.cosh_add, ← Real.sinh_add]
  exact Real.cosh_sq_sub_sinh_sq (a + b)

/-- Exact degree-12 Cauchy-Binet identity: the 3x3 Hankel determinant of 3 real modes equals w₁w₂w₃ * Vandermonde(t₁²,t₂²,t₃²)². -/
theorem hankel_3x3_vandermonde_sq_identity (w₁ w₂ w₃ t₁ t₂ t₃ : ℝ) :
    let m0 := w₁ + w₂ + w₃; let m2 := w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2 + w₃ * t₃ ^ 2; let m4 := w₁ * t₁ ^ 4 + w₂ * t₂ ^ 4 + w₃ * t₃ ^ 4; let m6 := w₁ * t₁ ^ 6 + w₂ * t₂ ^ 6 + w₃ * t₃ ^ 6; let m8 := w₁ * t₁ ^ 8 + w₂ * t₂ ^ 8 + w₃ * t₃ ^ 8; m0 * (m4 * m8 - m6 ^ 2) - m2 * (m2 * m8 - m4 * m6) + m4 * (m2 * m6 - m4 ^ 2) = w₁ * w₂ * w₃ * (t₁ ^ 2 - t₂ ^ 2) ^ 2 * (t₁ ^ 2 - t₃ ^ 2) ^ 2 * (t₂ ^ 2 - t₃ ^ 2) ^ 2 := by
  dsimp only
  ring

/-- For any 3 real spectral modes with weights w₁, w₂, w₃ ≥ 0, the 3x3 Hankel determinant is unconditionally ≥ 0. -/
theorem hankel_3x3_three_mode_nonneg {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (t₁ t₂ t₃ : ℝ) :
    let m0 := w₁ + w₂ + w₃; let m2 := w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2 + w₃ * t₃ ^ 2; let m4 := w₁ * t₁ ^ 4 + w₂ * t₂ ^ 4 + w₃ * t₃ ^ 4; let m6 := w₁ * t₁ ^ 6 + w₂ * t₂ ^ 6 + w₃ * t₃ ^ 6; let m8 := w₁ * t₁ ^ 8 + w₂ * t₂ ^ 8 + w₃ * t₃ ^ 8; 0 ≤ m0 * (m4 * m8 - m6 ^ 2) - m2 * (m2 * m8 - m4 * m6) + m4 * (m2 * m6 - m4 ^ 2) := by
  dsimp only
  rw [hankel_3x3_vandermonde_sq_identity w₁ w₂ w₃ t₁ t₂ t₃]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hw₁ hw₂) hw₃) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

/-- The degree-4 Hermite polynomial H₄(x) = x⁴ - 6x² + 3 satisfies H₄(x) = (x² - 3)² - 6. -/
theorem hermite_deg4_biquadratic_identity (x : ℝ) :
    x ^ 4 - 6 * x ^ 2 + 3 = (x ^ 2 - 3) ^ 2 - 6 := by
  ring

/-- For H₄(x) = a₄x⁴ + a₃x³ + a₂x² + a₁x + a₀ with (1, 0, -6, 0, 3), the quartic discriminant Δ₄ = 27648 > 0. -/
theorem jensen_deg4_hermite_discriminant_pos  :
    let a : ℝ := 1; let b : ℝ := 0; let c : ℝ := -6; let d : ℝ := 0; let e : ℝ := 3; 256 * a ^ 3 * e ^ 3 - 192 * a ^ 2 * b * d * e ^ 2 - 128 * a ^ 2 * c ^ 2 * e ^ 2 + 144 * a ^ 2 * c * d ^ 2 * e - 27 * a ^ 2 * d ^ 4 + 144 * a * b ^ 2 * c * e ^ 2 - 6 * a * b ^ 2 * d ^ 2 * e - 80 * a * b * c ^ 2 * d * e + 18 * a * b * c * d ^ 3 + 16 * a * c ^ 4 * e - 4 * a * c ^ 3 * d ^ 2 - 27 * b ^ 4 * e ^ 2 + 18 * b ^ 3 * c * d * e - 4 * b ^ 3 * d ^ 3 - 4 * b ^ 2 * c ^ 3 * e + b ^ 2 * c ^ 2 * d ^ 2 = 27648 := by
  dsimp only
  norm_num

/-- Two consecutive Turán inequalities a₁² ≥ a₀a₂ and a₂² ≥ a₁a₃ (with a₁,a₂ > 0, a₀,a₃ ≥ 0) imply the higher-order Turán gap a₁a₂ ≥ a₀a₃. -/
theorem newton_turan_log_concavity_chain {a₀ a₁ a₂ a₃ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (ha3 : 0 ≤ a₃) (ht1 : a₀ * a₂ ≤ a₁ ^ 2) (ht2 : a₁ * a₃ ≤ a₂ ^ 2) :
    a₀ * a₃ ≤ a₁ * a₂ := by
  have hmul : (a₀ * a₂) * (a₁ * a₃) ≤ a₁ ^ 2 * a₂ ^ 2 := mul_le_mul ht1 ht2 (mul_nonneg (le_of_lt h1) ha3) (sq_nonneg a₁)
  have hpos : 0 < a₁ * a₂ := mul_pos h1 h2
  nlinarith

/-- Exact 3x3 Sylvester criterion: if a > 0, D₂ = ac - b² > 0, and D₃ = det(M) ≥ 0, then the 3-mode quadratic form is ≥ 0. -/
theorem sylvester_3x3_quadratic_form_nonneg {a b c d e f : ℝ} (ha : 0 < a) (hd2 : 0 < a * c - b ^ 2) (hd3 : 0 ≤ a * (c * f - e ^ 2) - b * (b * f - d * e) + d * (b * e - c * d)) (x y z : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + 2 * d * x * z + c * y ^ 2 + 2 * e * y * z + f * z ^ 2 := by
  have hpos : 0 < a * (a * c - b ^ 2) := mul_pos ha hd2
  have hid : a * (a * c - b ^ 2) * (a * x ^ 2 + 2 * b * x * y + 2 * d * x * z + c * y ^ 2 + 2 * e * y * z + f * z ^ 2) = (a * c - b ^ 2) * (a * x + b * y + d * z) ^ 2 + ((a * c - b ^ 2) * y + (a * e - b * d) * z) ^ 2 + a * (a * (c * f - e ^ 2) - b * (b * f - d * e) + d * (b * e - c * d)) * z ^ 2 := by ring
  have hrhs : 0 ≤ (a * c - b ^ 2) * (a * x + b * y + d * z) ^ 2 + ((a * c - b ^ 2) * y + (a * e - b * d) * z) ^ 2 + a * (a * (c * f - e ^ 2) - b * (b * f - d * e) + d * (b * e - c * d)) * z ^ 2 := by
    have t1 : 0 ≤ (a * c - b ^ 2) * (a * x + b * y + d * z) ^ 2 := mul_nonneg (le_of_lt hd2) (sq_nonneg _)
    have t2 : 0 ≤ ((a * c - b ^ 2) * y + (a * e - b * d) * z) ^ 2 := sq_nonneg _
    have t3 : 0 ≤ a * (a * (c * f - e ^ 2) - b * (b * f - d * e) + d * (b * e - c * d)) * z ^ 2 := mul_nonneg (mul_nonneg (le_of_lt ha) hd3) (sq_nonneg _)
    linarith
  nlinarith

end PastFutureAlgebra
