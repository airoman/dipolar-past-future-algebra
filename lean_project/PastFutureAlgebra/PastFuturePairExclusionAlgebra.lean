import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 1: Past–Future Split-Complex Boosts & Pair Discriminant Exclusion

Formalizes even functional symmetry, split-complex hyperbolic norm invariance,
Euclidean energy rigidity on the critical equator, and Jensen pair discriminant exclusion.
-/

namespace PastFutureAlgebra

/-- Even functional symmetry alone (cosh(-δt) = cosh(δt)) holds for ALL δ ∈ ℝ, including δ ≠ 0. -/
theorem functional_symmetry_allows_offline_pairs (δ t : ℝ) :
    Real.cosh ((-δ) * t) = Real.cosh (δ * t) := by
  rw [neg_mul, Real.cosh_neg]

/-- Split-complex past-future boost Z = cosh(δt) + j*sinh(δt) preserves hyperbolic norm = 1 for ALL δ. -/
theorem split_complex_hyperbolic_norm_invariant (δ t : ℝ) :
    Real.cosh (δ * t) ^ 2 - Real.sinh (δ * t) ^ 2 = 1 := by
  exact Real.cosh_sq_sub_sinh_sq (δ * t)

/-- Euclidean (Hilbert-space) energy cosh²(δt) + sinh²(δt) equals 1 + 2*sinh²(δt), forcing δ = 0 when = 1 (t ≠ 0). -/
theorem past_future_euclidean_energy_rigidity {δ t : ℝ} (ht : t ≠ 0) :
    Real.cosh (δ * t) ^ 2 + Real.sinh (δ * t) ^ 2 = 1 ↔ δ = 0 := by
  have hcs := Real.cosh_sq_sub_sinh_sq (δ * t)
  constructor
  · intro h
    have hsh2 : Real.sinh (δ * t) ^ 2 = 0 := by linarith
    have hsh : Real.sinh (δ * t) = 0 := sq_eq_zero_iff.mp hsh2
    have hmul : δ * t = 0 := by
      rw [Real.sinh_eq] at hsh
      have hexp : Real.exp (δ * t) = Real.exp (-(δ * t)) := by linarith
      have hneg : δ * t = -(δ * t) := Real.exp_injective hexp
      linarith
    exact (mul_eq_zero.mp hmul).resolve_right ht
  · intro hδ
    rw [hδ, zero_mul, Real.cosh_zero, Real.sinh_zero]
    norm_num

/-- Symmetric pair exclusion via non-negative Jensen discriminant: -δ² ≥ 0 ↔ δ = 0. -/
theorem jensen_pair_discriminant_exclusion (δ : ℝ) :
    0 ≤ -(δ ^ 2) ↔ δ = 0 := by
  constructor
  · intro h
    have hsq : δ ^ 2 = 0 := by nlinarith [sq_nonneg δ]
    exact sq_eq_zero_iff.mp hsq
  · intro h
    rw [h]; norm_num

end PastFutureAlgebra
