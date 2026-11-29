import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 2: Cayley–Poincaré–Clifford Equatorial Algebra

Formalizes the Cayley asymmetry coordinate `tanh(δ t) ∈ (-1, 1)`, the exact
past–future ratio identity, equatorial rigidity, and the Clifford–Cayley energy identity.
-/

namespace PastFutureAlgebra

/-- Exact Poincaré–Cayley metric identity: 1 - tanh²(x) = 1 / cosh²(x). -/
theorem cayley_one_sub_tanh_sq_eq_inv_cosh_sq (x : ℝ) :
    1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  have hch : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]
  have hcs := Real.cosh_sq_sub_sinh_sq x
  linarith

/-- The Past–Future Cayley asymmetry u = tanh(x) satisfies u² < 1 strictly for all x ∈ ℝ. -/
theorem cayley_asymmetry_sq_lt_one (x : ℝ) :
    Real.tanh x ^ 2 < 1 := by
  have h := cayley_one_sub_tanh_sq_eq_inv_cosh_sq x
  have hpos : 0 < 1 / Real.cosh x ^ 2 := by positivity
  linarith

/-- Exact Cayley reconstruction of the Past–Future ratio: (1 + tanh(x)) / (1 - tanh(x)) = exp(2x). -/
theorem cayley_past_future_ratio_identity (x : ℝ) :
    (1 + Real.tanh x) / (1 - Real.tanh x) = Real.exp (2 * x) := by
  have hch : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hsub : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hadd : Real.cosh x + Real.sinh x = Real.exp x := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hsub_ne : Real.cosh x - Real.sinh x ≠ 0 := by rw [hsub]; exact ne_of_gt hexp_pos
  rw [Real.tanh_eq_sinh_div_cosh]
  have h1 : 1 + Real.sinh x / Real.cosh x = (Real.cosh x + Real.sinh x) / Real.cosh x := by
    field_simp [hch]
  have h2 : 1 - Real.sinh x / Real.cosh x = (Real.cosh x - Real.sinh x) / Real.cosh x := by
    field_simp [hch]
  rw [h1, h2, div_div_div_cancel_right₀ hch, hadd, hsub]
  rw [← Real.exp_sub]
  congr 1; ring

/-- Cayley asymmetry vanishes if and only if δ = 0 (for t ≠ 0): tanh(δt) = 0 ↔ δ = 0. -/
theorem cayley_equatorial_rigidity {δ t : ℝ} (ht : t ≠ 0) :
    Real.tanh (δ * t) = 0 ↔ δ = 0 := by
  have hch : Real.cosh (δ * t) ≠ 0 := ne_of_gt (Real.cosh_pos (δ * t))
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff]
  constructor
  · intro h
    have hsh : Real.sinh (δ * t) = 0 := h.resolve_right hch
    rw [Real.sinh_eq] at hsh
    have hexp : Real.exp (δ * t) = Real.exp (-(δ * t)) := by linarith
    have hneg : δ * t = -(δ * t) := Real.exp_injective hexp
    have hmul : δ * t = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right ht
  · intro hδ
    left; rw [hδ, zero_mul, Real.sinh_zero]

/-- Clifford Torus energy equals the exact Past–Future light-cone energy average: cosh²(x) + sinh²(x) = (exp(x)² + exp(-x)²) / 2. -/
theorem clifford_lightcone_energy_identity (x : ℝ) :
    Real.cosh x ^ 2 + Real.sinh x ^ 2 = (Real.exp x ^ 2 + Real.exp (-x) ^ 2) / 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- Master Unification: Clifford Torus energy equals the Cayley–Poincaré metric factor (1 + tanh²(x)) / (1 - tanh²(x)). -/
theorem clifford_cayley_energy_identity (x : ℝ) :
    Real.cosh x ^ 2 + Real.sinh x ^ 2 = (1 + Real.tanh x ^ 2) / (1 - Real.tanh x ^ 2) := by
  have hch : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hden : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := cayley_one_sub_tanh_sq_eq_inv_cosh_sq x
  rw [hden, Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]

end PastFutureAlgebra
