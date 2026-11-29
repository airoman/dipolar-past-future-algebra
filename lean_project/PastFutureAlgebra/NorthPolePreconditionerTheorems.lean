import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 7: North-Pole Jacobi Preconditioning & Schur–Cholesky Congruence

Formalizes scale-invariant Jacobi diagonal preconditioning margins, exact
Schur–Cholesky factorizations, and PSD preservation under congruence.
-/

namespace PastFutureAlgebra

/-- Scale-invariant Jacobi preconditioned quadratic form margin: x^2 + 2*rho*x*y + y^2 >= (1 - |rho|)*(x^2 + y^2). -/
theorem north_pole_jacobi_preconditioner_margin (rho x y : ℝ) :
    (1 - |rho|) * (x ^ 2 + y ^ 2) ≤ x ^ 2 + 2 * rho * x * y + y ^ 2 := by
  have h1 : -|rho| ≤ rho := neg_abs_le rho
  have h2 : rho ≤ |rho| := le_abs_self rho
  have hxy : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have hxy2 : 0 ≤ (x + y) ^ 2 := sq_nonneg _
  have hmul : -(|rho| * (x ^ 2 + y ^ 2)) ≤ 2 * rho * x * y := by
    have habs : |2 * x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have h3 : |2 * rho * x * y| = |rho| * |2 * x * y| := by
      have : 2 * rho * x * y = rho * (2 * x * y) := by ring
      rw [this, abs_mul]
    have h4 : |2 * rho * x * y| ≤ |rho| * (x ^ 2 + y ^ 2) := by
      rw [h3]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg rho)
    linarith [(abs_le.mp h4).1]
  linarith

/-- Exact 2x2 Schur-Cholesky congruence identity: a*x^2 + 2*b*x*y + c*y^2 = a*(x + (b/a)*y)^2 + ((a*c - b^2)/a)*y^2. -/
theorem north_pole_schur_cholesky_exact_identity {a : ℝ} (ha : a ≠ 0) (b c x y : ℝ) :
    a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = a * (x + (b / a) * y) ^ 2 + ((a * c - b ^ 2) / a) * y ^ 2 := by
  field_simp [ha]
  ring

/-- Diagonal spectral congruence preserves positive semidefiniteness for any scaling d1, d2. -/
theorem north_pole_congruence_preserves_psd {a b c d1 d2 x y : ℝ} (hpsd : ∀ u v : ℝ, 0 ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2) :
    0 ≤ (a * d1 ^ 2) * x ^ 2 + 2 * (b * d1 * d2) * x * y + (c * d2 ^ 2) * y ^ 2 := by
  have h := hpsd (d1 * x) (d2 * y)
  linarith [show (a * d1 ^ 2) * x ^ 2 + 2 * (b * d1 * d2) * x * y + (c * d2 ^ 2) * y ^ 2 = a * (d1 * x) ^ 2 + 2 * b * (d1 * x) * (d2 * y) + c * (d2 * y) ^ 2 by ring]

end PastFutureAlgebra
