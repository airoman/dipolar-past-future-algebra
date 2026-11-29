import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 9: North-Pole 3×3 Triangular Cholesky Band Preconditioner

Formalizes exact 3×3 lower-triangular Cholesky congruence diagonalization and
nonnegativity of the diagonalized quadratic form under positive Schur pivots:
1. `north_pole_3x3_triangular_cholesky_exact`:
   Any 3×3 symmetric quadratic form with `a ≠ 0` and Schur pivot `d2 = c - b²/a ≠ 0`
   diagonalizes identically into `a * y1² + d2 * y2² + d3 * y3²`.
2. `north_pole_3x3_cholesky_nonneg`:
   Whenever all three Schur pivots satisfy `a > 0`, `d2 > 0`, `d3 > 0`, the
   diagonalized quadratic form satisfies `0 ≤ a * y1² + d2 * y2² + d3 * y3²`.
-/

namespace PastFutureAlgebra

/-- Exact 3×3 Triangular Cholesky Congruence Diagonalization (zero off-diagonal terms!). -/
theorem north_pole_3x3_triangular_cholesky_exact
    {a b c e g f x1 x2 x3 : ℝ} (ha : a ≠ 0) (hd2 : c - b ^ 2 / a ≠ 0) :
    let d2 := c - b ^ 2 / a
    let h := g - b * e / a
    let d3 := f - e ^ 2 / a - h ^ 2 / d2
    let y1 := x1 + (b / a) * x2 + (e / a) * x3
    let y2 := x2 + (h / d2) * x3
    let y3 := x3
    a * x1 ^ 2 + 2 * b * x1 * x2 + 2 * e * x1 * x3 + c * x2 ^ 2 + 2 * g * x2 * x3 + f * x3 ^ 2 =
    a * y1 ^ 2 + d2 * y2 ^ 2 + d3 * y3 ^ 2 := by
  intro d2 h d3 y1 y2 y3
  simp only [d2, h, d3, y1, y2, y3] at hd2 ⊢
  have hac : a * c - b ^ 2 ≠ 0 := by
    intro h0
    apply hd2
    field_simp [ha]
    linarith
  field_simp [ha, hd2, hac]
  ring

/-- Nonnegativity of the 3×3 Cholesky-diagonalized quadratic form under positive Schur pivots:
    if `a > 0`, `d2 > 0`, `d3 > 0`, then `0 ≤ a * y1² + d2 * y2² + d3 * y3²`
    with zero off-diagonal Gershgorin leakage. -/
theorem north_pole_3x3_cholesky_nonneg
    {a d2 d3 y1 y2 y3 : ℝ} (ha : 0 < a) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    0 ≤ a * y1 ^ 2 + d2 * y2 ^ 2 + d3 * y3 ^ 2 := by
  positivity

end PastFutureAlgebra
