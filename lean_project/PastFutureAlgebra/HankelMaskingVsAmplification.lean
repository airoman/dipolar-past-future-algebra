import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 10: 2×2 Hankel Masking vs. 3×3 Amplification & Cayley Addition Law

Formalizes the exact 2×2 masking vs. 3×3 amplification phenomenon for hybrid spectra
and the hyperbolic tangent Cayley addition law on `(-1, 1)`.
-/

namespace PastFutureAlgebra

/-- For 1 real mode t₁ + 1 off-line pair (t₀ ± iδ), H₂ = 2(t₁² - t₀² + δ²)² - 24 t₀² δ². -/
theorem hybrid_hankel_2x2_exact_masking_law (t₁ t₀ δ : ℝ) :
    let m0 := (3 : ℝ); let m2 := t₁ ^ 2 + 2 * (t₀ ^ 2 - δ ^ 2); let m4 := t₁ ^ 4 + 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); m0 * m4 - m2 ^ 2 = 2 * (t₁ ^ 2 - t₀ ^ 2 + δ ^ 2) ^ 2 - 24 * t₀ ^ 2 * δ ^ 2 := by
  dsimp only
  ring

/-- Masking-Amplification Theorem: whenever (t₁² - t₀² + δ²)² > 12 t₀² δ² (with t₀ ≠ 0, δ ≠ 0), H₂ > 0 (masked) while det H₃ < 0 (amplified violation). -/
theorem hankel_2x2_masked_while_3x3_violated {t₁ t₀ δ : ℝ} (ht₀ : t₀ ≠ 0) (hδ : δ ≠ 0) (hgap : 12 * t₀ ^ 2 * δ ^ 2 < (t₁ ^ 2 - t₀ ^ 2 + δ ^ 2) ^ 2) :
    let m0 := (3 : ℝ); let m2 := t₁ ^ 2 + 2 * (t₀ ^ 2 - δ ^ 2); let m4 := t₁ ^ 4 + 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); let m6 := t₁ ^ 6 + 2 * (t₀ ^ 6 - 15 * t₀ ^ 4 * δ ^ 2 + 15 * t₀ ^ 2 * δ ^ 4 - δ ^ 6); let m8 := t₁ ^ 8 + 2 * (t₀ ^ 8 - 28 * t₀ ^ 6 * δ ^ 2 + 70 * t₀ ^ 4 * δ ^ 4 - 28 * t₀ ^ 2 * δ ^ 6 + δ ^ 8); (0 < m0 * m4 - m2 ^ 2) ∧ (m0 * (m4 * m8 - m6 ^ 2) - m2 * (m2 * m8 - m4 * m6) + m4 * (m2 * m6 - m4 ^ 2) < 0) := by
  dsimp only
  constructor
  · have h2 := hybrid_hankel_2x2_exact_masking_law t₁ t₀ δ
    dsimp only at h2
    linarith
  · have h3 : (3 : ℝ) * ((t₁ ^ 4 + 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4)) * (t₁ ^ 8 + 2 * (t₀ ^ 8 - 28 * t₀ ^ 6 * δ ^ 2 + 70 * t₀ ^ 4 * δ ^ 4 - 28 * t₀ ^ 2 * δ ^ 6 + δ ^ 8)) - (t₁ ^ 6 + 2 * (t₀ ^ 6 - 15 * t₀ ^ 4 * δ ^ 2 + 15 * t₀ ^ 2 * δ ^ 4 - δ ^ 6)) ^ 2) - (t₁ ^ 2 + 2 * (t₀ ^ 2 - δ ^ 2)) * ((t₁ ^ 2 + 2 * (t₀ ^ 2 - δ ^ 2)) * (t₁ ^ 8 + 2 * (t₀ ^ 8 - 28 * t₀ ^ 6 * δ ^ 2 + 70 * t₀ ^ 4 * δ ^ 4 - 28 * t₀ ^ 2 * δ ^ 6 + δ ^ 8)) - (t₁ ^ 4 + 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4)) * (t₁ ^ 6 + 2 * (t₀ ^ 6 - 15 * t₀ ^ 4 * δ ^ 2 + 15 * t₀ ^ 2 * δ ^ 4 - δ ^ 6))) + (t₁ ^ 4 + 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4)) * ((t₁ ^ 2 + 2 * (t₀ ^ 2 - δ ^ 2)) * (t₁ ^ 6 + 2 * (t₀ ^ 6 - 15 * t₀ ^ 4 * δ ^ 2 + 15 * t₀ ^ 2 * δ ^ 4 - δ ^ 6)) - (t₁ ^ 4 + 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4)) ^ 2) = -(16 * t₀ ^ 2 * δ ^ 2 * ((t₁ ^ 2 - t₀ ^ 2 + δ ^ 2) ^ 2 + 4 * t₀ ^ 2 * δ ^ 2) ^ 2) := by ring
    rw [h3]
    have ht2 : 0 < t₀ ^ 2 := sq_pos_of_ne_zero ht₀
    have hd2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
    have hinner : 0 < (t₁ ^ 2 - t₀ ^ 2 + δ ^ 2) ^ 2 + 4 * t₀ ^ 2 * δ ^ 2 := by
      nlinarith [sq_nonneg (t₁ ^ 2 - t₀ ^ 2 + δ ^ 2)]
    have hpos : 0 < 16 * t₀ ^ 2 * δ ^ 2 * ((t₁ ^ 2 - t₀ ^ 2 + δ ^ 2) ^ 2 + 4 * t₀ ^ 2 * δ ^ 2) ^ 2 := by
      positivity
    linarith

/-- Relativistic Cayley composition denominator is strictly positive: 1 + tanh(a) * tanh(b) > 0. -/
theorem cayley_addition_denom_pos (a b : ℝ) :
    0 < 1 + Real.tanh a * Real.tanh b := by
  have ha : Real.cosh a > 0 := Real.cosh_pos a
  have hb : Real.cosh b > 0 := Real.cosh_pos b
  have hab : Real.cosh (a + b) > 0 := Real.cosh_pos (a + b)
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hid : 1 + Real.sinh a / Real.cosh a * (Real.sinh b / Real.cosh b) = Real.cosh (a + b) / (Real.cosh a * Real.cosh b) := by
    rw [Real.cosh_add]
    field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [hid]
  exact div_pos hab (mul_pos ha hb)

/-- Exact Einstein/Cayley velocity-addition law for Past–Future dipolar boosts: tanh(a + b) = (tanh a + tanh b) / (1 + tanh a * tanh b). -/
theorem cayley_tanh_addition_law (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have ha : Real.cosh a ≠ 0 := ne_of_gt (Real.cosh_pos a)
  have hb : Real.cosh b ≠ 0 := ne_of_gt (Real.cosh_pos b)
  have hab : Real.cosh (a + b) ≠ 0 := ne_of_gt (Real.cosh_pos (a + b))
  have hden : 1 + Real.tanh a * Real.tanh b ≠ 0 := ne_of_gt (cayley_addition_denom_pos a b)
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  rw [Real.sinh_add, Real.cosh_add]
  field_simp [ha, hb]

end PastFutureAlgebra
