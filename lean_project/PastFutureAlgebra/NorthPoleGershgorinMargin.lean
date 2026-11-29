import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Module 8: North-Pole 3×3 Gershgorin Preconditioned Margin

Formalizes the elementary AM–GM off-diagonal bound and the 3×3 symmetric unit-diagonal
Jacobi-preconditioned Gershgorin lower bound `c₀ * (x₁² + x₂² + x₃²)`.
-/

namespace PastFutureAlgebra

open Finset

/-- Elementary AM-GM bound used in Gershgorin quadratic form estimation:
    `-|a| * (x^2 + y^2) / 2 ≤ a * x * y`. -/
theorem am_gm_off_diag (a x y : ℝ) :
    -(|a| * (x ^ 2 + y ^ 2) / 2) ≤ a * x * y := by
  have habs : |2 * x * y| ≤ x ^ 2 + y ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have hmul : |2 * a * x * y| ≤ |a| * (x ^ 2 + y ^ 2) := by
    have h1 : 2 * a * x * y = a * (2 * x * y) := by ring
    rw [h1, abs_mul]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg a)
  linarith [(abs_le.mp hmul).1]

/-- 3×3 Jacobi-Preconditioned Gershgorin Uniform Margin Theorem:
    If off-diagonal correlation sums are bounded by `1 - c₀` on every row,
    the 3×3 quadratic form is strictly bounded below by `c₀ * (x₁² + x₂² + x₃²)`. -/
theorem north_pole_3x3_gershgorin_margin
    {r12 r13 r23 c0 x1 x2 x3 : ℝ}
    (h1 : |r12| + |r13| ≤ 1 - c0)
    (h2 : |r12| + |r23| ≤ 1 - c0)
    (h3 : |r13| + |r23| ≤ 1 - c0) :
    c0 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
    x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + 2 * r12 * x1 * x2 + 2 * r13 * x1 * x3 + 2 * r23 * x2 * x3 := by
  have b12 := am_gm_off_diag r12 x1 x2
  have b13 := am_gm_off_diag r13 x1 x3
  have b23 := am_gm_off_diag r23 x2 x3
  have hx1 : 0 ≤ x1 ^ 2 := sq_nonneg x1
  have hx2 : 0 ≤ x2 ^ 2 := sq_nonneg x2
  have hx3 : 0 ≤ x3 ^ 2 := sq_nonneg x3
  have m1 : (|r12| + |r13|) * x1 ^ 2 ≤ (1 - c0) * x1 ^ 2 :=
    mul_le_mul_of_nonneg_right h1 hx1
  have m2 : (|r12| + |r23|) * x2 ^ 2 ≤ (1 - c0) * x2 ^ 2 :=
    mul_le_mul_of_nonneg_right h2 hx2
  have m3 : (|r13| + |r23|) * x3 ^ 2 ≤ (1 - c0) * x3 ^ 2 :=
    mul_le_mul_of_nonneg_right h3 hx3
  nlinarith

end PastFutureAlgebra
