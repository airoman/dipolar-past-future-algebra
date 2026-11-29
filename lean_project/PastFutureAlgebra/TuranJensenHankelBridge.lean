import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 3: Turán–Jensen Hyperbolicity & 2×2 Hankel Positivity Bridge

Formalizes multiplicative past–future conservation, AM–GM equatorial rigidity,
degree-2 and degree-3 Jensen discriminants, and Cauchy–Binet 2×2 Hankel identities.
-/

namespace PastFutureAlgebra

/-- Past P = exp(-δt) and Future F = exp(δt) satisfy exact multiplicative conservation P * F = 1. -/
theorem past_future_lightcone_conservation (δ t : ℝ) :
    Real.exp (-(δ * t)) * Real.exp (δ * t) = 1 := by
  rw [← Real.exp_add]
  simp

/-- Past + Future balance satisfies P + F ≥ 2 for all δ, t ∈ ℝ. -/
theorem past_future_am_gm_lower_bound (δ t : ℝ) :
    2 ≤ Real.exp (-(δ * t)) + Real.exp (δ * t) := by
  have hpos : 0 < Real.exp (δ * t) := Real.exp_pos (δ * t)
  have hsq : 0 ≤ (Real.exp (δ * t) - 1) ^ 2 := sq_nonneg _
  have hprod : Real.exp (-(δ * t)) * Real.exp (δ * t) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

/-- Past + Future equals 2 if and only if δ = 0 (for t ≠ 0), locking the mode to the critical equator. -/
theorem past_future_am_gm_equatorial_rigidity {δ t : ℝ} (ht : t ≠ 0) :
    Real.exp (-(δ * t)) + Real.exp (δ * t) = 2 ↔ δ = 0 := by
  constructor
  · intro h
    have hpos : 0 < Real.exp (δ * t) := Real.exp_pos (δ * t)
    have hprod : Real.exp (-(δ * t)) * Real.exp (δ * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq : (Real.exp (δ * t) - 1) ^ 2 = 0 := by nlinarith
    have heq1 : Real.exp (δ * t) = 1 := by
      have h0 := sq_eq_zero_iff.mp hsq
      linarith
    have hmul : δ * t = 0 := by
      apply Real.exp_injective
      rw [heq1, Real.exp_zero]
    exact (mul_eq_zero.mp hmul).resolve_right ht
  · intro hδ
    rw [hδ, zero_mul, neg_zero, Real.exp_zero]
    norm_num

/-- The squared Past–Future asymmetry (F - P)² equals 4 * sinh²(δt). -/
theorem past_future_asymmetry_energy_identity (δ t : ℝ) :
    (Real.exp (δ * t) - Real.exp (-(δ * t))) ^ 2 = 4 * Real.sinh (δ * t) ^ 2 := by
  rw [Real.sinh_eq]
  ring

/-- If 3 modes have total Euclidean Hilbert energy 3 at t ≠ 0, every single mode is locked to δ_k = 0. -/
theorem past_future_three_mode_energy_rigidity {δ₁ δ₂ δ₃ t : ℝ} (ht : t ≠ 0) :
    (Real.cosh (δ₁ * t) ^ 2 + Real.sinh (δ₁ * t) ^ 2) + (Real.cosh (δ₂ * t) ^ 2 + Real.sinh (δ₂ * t) ^ 2) + (Real.cosh (δ₃ * t) ^ 2 + Real.sinh (δ₃ * t) ^ 2) = 3 ↔ δ₁ = 0 ∧ δ₂ = 0 ∧ δ₃ = 0 := by
  have h1 := Real.cosh_sq_sub_sinh_sq (δ₁ * t)
  have h2 := Real.cosh_sq_sub_sinh_sq (δ₂ * t)
  have h3 := Real.cosh_sq_sub_sinh_sq (δ₃ * t)
  have s1 : 0 ≤ Real.sinh (δ₁ * t) ^ 2 := sq_nonneg _
  have s2 : 0 ≤ Real.sinh (δ₂ * t) ^ 2 := sq_nonneg _
  have s3 : 0 ≤ Real.sinh (δ₃ * t) ^ 2 := sq_nonneg _
  constructor
  · intro h
    have z1 : Real.sinh (δ₁ * t) ^ 2 = 0 := by linarith
    have z2 : Real.sinh (δ₂ * t) ^ 2 = 0 := by linarith
    have z3 : Real.sinh (δ₃ * t) ^ 2 = 0 := by linarith
    have f : ∀ δ : ℝ, Real.sinh (δ * t) ^ 2 = 0 → δ = 0 := by
      intro δ hz
      have hsh : Real.sinh (δ * t) = 0 := sq_eq_zero_iff.mp hz
      rw [Real.sinh_eq] at hsh
      have hexp : Real.exp (δ * t) = Real.exp (-(δ * t)) := by linarith
      have hneg : δ * t = -(δ * t) := Real.exp_injective hexp
      have hmul : δ * t = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right ht
    exact ⟨f δ₁ z1, f δ₂ z2, f δ₃ z3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp
    norm_num

/-- The discriminant of the degree-2 Jensen polynomial J^{2,n}(x) = a₀ + 2a₁x + a₂x² is 4*(a₁² - a₀a₂). -/
theorem jensen_deg2_discriminant_eq_four_turan (a₀ a₁ a₂ : ℝ) :
    (2 * a₁) ^ 2 - 4 * a₀ * a₂ = 4 * (a₁ ^ 2 - a₀ * a₂) := by
  ring

/-- Degree-2 Jensen hyperbolicity (discriminant ≥ 0) is equivalent to the Turán inequality a₁² ≥ a₀a₂. -/
theorem jensen_deg2_hyperbolic_iff_turan (a₀ a₁ a₂ : ℝ) :
    0 ≤ (2 * a₁) ^ 2 - 4 * a₀ * a₂ ↔ a₀ * a₂ ≤ a₁ ^ 2 := by
  constructor <;> intro h <;> linarith

/-- For the degree-3 Hermite polynomial H₃(x) = x³ - 3x (coefficients a₀=0, a₁=-1, a₂=0, a₃=1), the cubic Jensen discriminant Δ₃ = 108 > 0. -/
theorem jensen_deg3_hermite_fixed_point_discriminant  :
    let a₀ : ℝ := 0; let a₁ : ℝ := -1; let a₂ : ℝ := 0; let a₃ : ℝ := 1; 27 * (3 * a₁ ^ 2 * a₂ ^ 2 - 4 * a₀ * a₂ ^ 3 - 4 * a₁ ^ 3 * a₃ + 6 * a₀ * a₁ * a₂ * a₃ - a₀ ^ 2 * a₃ ^ 2) = 108 := by
  norm_num

/-- For 2 real spectral modes (w₁, t₁), (w₂, t₂), the 2x2 Hankel determinant m₀m₄ - m₂² equals w₁w₂(t₁² - t₂²)². -/
theorem hankel_two_mode_cauchy_binet_identity (w₁ w₂ t₁ t₂ : ℝ) :
    (w₁ + w₂) * (w₁ * t₁ ^ 4 + w₂ * t₂ ^ 4) - (w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2) ^ 2 = w₁ * w₂ * (t₁ ^ 2 - t₂ ^ 2) ^ 2 := by
  ring

/-- For non-negative weights w₁, w₂ ≥ 0 and real frequencies t₁, t₂ ∈ ℝ, the 2x2 Hankel determinant m₀m₄ - m₂² ≥ 0. -/
theorem hankel_two_mode_nonneg {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (t₁ t₂ : ℝ) :
    0 ≤ (w₁ + w₂) * (w₁ * t₁ ^ 4 + w₂ * t₂ ^ 4) - (w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2) ^ 2 := by
  have hid : (w₁ + w₂) * (w₁ * t₁ ^ 4 + w₂ * t₂ ^ 4) - (w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2) ^ 2 = w₁ * w₂ * (t₁ ^ 2 - t₂ ^ 2) ^ 2 := by ring
  rw [hid]
  exact mul_nonneg (mul_nonneg hw₁ hw₂) (sq_nonneg _)

/-- For 3 real spectral modes, m₀m₄ - m₂² is an exact sum of pairwise squared spectral gaps. -/
theorem hankel_three_mode_cauchy_binet_identity (w₁ w₂ w₃ t₁ t₂ t₃ : ℝ) :
    (w₁ + w₂ + w₃) * (w₁ * t₁ ^ 4 + w₂ * t₂ ^ 4 + w₃ * t₃ ^ 4) - (w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2 + w₃ * t₃ ^ 2) ^ 2 = w₁ * w₂ * (t₁ ^ 2 - t₂ ^ 2) ^ 2 + w₁ * w₃ * (t₁ ^ 2 - t₃ ^ 2) ^ 2 + w₂ * w₃ * (t₂ ^ 2 - t₃ ^ 2) ^ 2 := by
  ring

/-- If m₀ > 0 and Hankel determinant m₀m₂ - m₁² ≥ 0, then the 2x2 Weil/Hankel quadratic form m₀x² + 2m₁xy + m₂y² ≥ 0. -/
theorem hankel_sylvester_quadratic_form_nonneg {m₀ m₁ m₂ : ℝ} (hm₀ : 0 < m₀) (hdet : 0 ≤ m₀ * m₂ - m₁ ^ 2) (x y : ℝ) :
    0 ≤ m₀ * x ^ 2 + 2 * m₁ * x * y + m₂ * y ^ 2 := by
  have hmul : 0 ≤ m₀ * (m₀ * x ^ 2 + 2 * m₁ * x * y + m₂ * y ^ 2) := by
    have hid : m₀ * (m₀ * x ^ 2 + 2 * m₁ * x * y + m₂ * y ^ 2) = (m₀ * x + m₁ * y) ^ 2 + (m₀ * m₂ - m₁ ^ 2) * y ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg (m₀ * x + m₁ * y), sq_nonneg y]
  nlinarith

end PastFutureAlgebra
