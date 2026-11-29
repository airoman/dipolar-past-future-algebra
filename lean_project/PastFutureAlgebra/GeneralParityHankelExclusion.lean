import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 6: Explicit Negative-Energy Witnesses & Two-Pair Parity Cancellation

Formalizes explicit Weil/Hankel negative-energy test vectors for off-line pairs
and exact parity sign cancellation in two-pair 2×2 Hankel determinants.
-/

namespace PastFutureAlgebra

/-- Explicit Weil/Hankel test vector x = -(t₀² - δ²), y = 1 yields exact negative energy -8 t₀² δ² for an off-line pair. -/
theorem offline_pair_explicit_negative_energy_witness (t₀ δ : ℝ) :
    let m0 := (2 : ℝ); let m2 := 2 * (t₀ ^ 2 - δ ^ 2); let m4 := 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); let x := -(t₀ ^ 2 - δ ^ 2); let y := (1 : ℝ); m0 * x ^ 2 + 2 * m2 * x * y + m4 * y ^ 2 = -(8 * t₀ ^ 2 * δ ^ 2) := by
  dsimp only
  ring

/-- Whenever t₀ ≠ 0 and δ ≠ 0, the explicit test vector achieves strictly negative Hankel/Weil energy < 0. -/
theorem offline_pair_strictly_negative_energy_of_ne_zero {t₀ δ : ℝ} (ht₀ : t₀ ≠ 0) (hδ : δ ≠ 0) :
    let m0 := (2 : ℝ); let m2 := 2 * (t₀ ^ 2 - δ ^ 2); let m4 := 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); let x := -(t₀ ^ 2 - δ ^ 2); let y := (1 : ℝ); m0 * x ^ 2 + 2 * m2 * x * y + m4 * y ^ 2 < 0 := by
  dsimp only
  rw [offline_pair_explicit_negative_energy_witness t₀ δ]
  have ht2 : 0 < t₀ ^ 2 := sq_pos_of_ne_zero ht₀
  have hd2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  nlinarith

/-- Exact 2x2 Hankel determinant for two off-line Past–Future pairs (t₁ ± iδ₁) and (t₂ ± iδ₂). -/
theorem two_offline_pairs_hankel_2x2_exact_identity (t₁ δ₁ t₂ δ₂ : ℝ) :
    let m0 := (4 : ℝ); let m2 := 2 * (t₁ ^ 2 - δ₁ ^ 2) + 2 * (t₂ ^ 2 - δ₂ ^ 2); let m4 := 2 * (t₁ ^ 4 - 6 * t₁ ^ 2 * δ₁ ^ 2 + δ₁ ^ 4) + 2 * (t₂ ^ 4 - 6 * t₂ ^ 2 * δ₂ ^ 2 + δ₂ ^ 4); m0 * m4 - m2 ^ 2 = 4 * ((t₁ ^ 2 - δ₁ ^ 2) - (t₂ ^ 2 - δ₂ ^ 2)) ^ 2 - 32 * t₁ ^ 2 * δ₁ ^ 2 - 32 * t₂ ^ 2 * δ₂ ^ 2 := by
  dsimp only
  ring

/-- Parity sign law (-1)^2 = +1: the product of two off-line pair Vandermonde factors is non-negative, explaining why full Sylvester–Hamburger positivity (all minors) is required. -/
theorem two_offline_pairs_parity_sign_cancellation (t₁ δ₁ t₂ δ₂ : ℝ) :
    0 ≤ (-(16 * t₁ ^ 2 * δ₁ ^ 2)) * (-(16 * t₂ ^ 2 * δ₂ ^ 2)) := by
  have hid : (-(16 * t₁ ^ 2 * δ₁ ^ 2)) * (-(16 * t₂ ^ 2 * δ₂ ^ 2)) = (16 * t₁ * δ₁ * t₂ * δ₂) ^ 2 := by ring
  rw [hid]
  exact sq_nonneg _

end PastFutureAlgebra
