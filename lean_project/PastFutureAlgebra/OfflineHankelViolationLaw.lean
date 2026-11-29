import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Module 5: Off-Line Pair Hankel Violation Laws (2×2 & 3×3)

Formalizes exact 2×2 and 3×3 Hankel determinant identities for off-line conjugate pairs
and hybrid real-plus-offline spectral configurations.
-/

namespace PastFutureAlgebra

/-- For a single off-line Past–Future pair (t₀ ± iδ), the 2x2 Hankel determinant is identically -16 t₀² δ². -/
theorem offline_pair_hankel_2x2_exact_identity (t₀ δ : ℝ) :
    let m0 := (2 : ℝ); let m2 := 2 * (t₀ ^ 2 - δ ^ 2); let m4 := 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); m0 * m4 - m2 ^ 2 = -(16 * t₀ ^ 2 * δ ^ 2) := by
  dsimp only
  ring

/-- For t₀ ≠ 0, the 2x2 Hankel determinant of a Past–Future pair is ≥ 0 if and only if δ = 0. -/
theorem offline_pair_hankel_2x2_nonneg_iff_equatorial {t₀ δ : ℝ} (ht₀ : t₀ ≠ 0) :
    let m0 := (2 : ℝ); let m2 := 2 * (t₀ ^ 2 - δ ^ 2); let m4 := 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); 0 ≤ m0 * m4 - m2 ^ 2 ↔ δ = 0 := by
  dsimp only
  rw [offline_pair_hankel_2x2_exact_identity t₀ δ]
  constructor
  · intro h
    have hsq : t₀ ^ 2 * δ ^ 2 = 0 := by nlinarith [sq_nonneg (t₀ * δ)]
    have ht2 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 ht₀
    have hd2 : δ ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left ht2
    exact sq_eq_zero_iff.mp hd2
  · intro hδ
    rw [hδ]; norm_num

/-- A single Past–Future pair (rank 2) has identically vanishing 3x3 Hankel determinant. -/
theorem offline_pair_hankel_3x3_vanishes (t₀ δ : ℝ) :
    let m0 := (2 : ℝ); let m2 := 2 * (t₀ ^ 2 - δ ^ 2); let m4 := 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); let m6 := 2 * (t₀ ^ 6 - 15 * t₀ ^ 4 * δ ^ 2 + 15 * t₀ ^ 2 * δ ^ 4 - δ ^ 6); let m8 := 2 * (t₀ ^ 8 - 28 * t₀ ^ 6 * δ ^ 2 + 70 * t₀ ^ 4 * δ ^ 4 - 28 * t₀ ^ 2 * δ ^ 6 + δ ^ 8); m0 * (m4 * m8 - m6 ^ 2) - m2 * (m2 * m8 - m4 * m6) + m4 * (m2 * m6 - m4 ^ 2) = 0 := by
  dsimp only
  ring

/-- Exact degree-12 Unmaskable 3x3 Hankel Violation: 1 real mode t₁ + 1 off-line pair (t₀ ± iδ) gives det H₃ = -16 t₀² δ² ((t₁² - t₀² + δ²)² + 4 t₀² δ²)². -/
theorem hybrid_real_plus_offline_pair_hankel_3x3_exact_identity (t₁ t₀ δ : ℝ) :
    let m0 := (3 : ℝ); let m2 := t₁ ^ 2 + 2 * (t₀ ^ 2 - δ ^ 2); let m4 := t₁ ^ 4 + 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); let m6 := t₁ ^ 6 + 2 * (t₀ ^ 6 - 15 * t₀ ^ 4 * δ ^ 2 + 15 * t₀ ^ 2 * δ ^ 4 - δ ^ 6); let m8 := t₁ ^ 8 + 2 * (t₀ ^ 8 - 28 * t₀ ^ 6 * δ ^ 2 + 70 * t₀ ^ 4 * δ ^ 4 - 28 * t₀ ^ 2 * δ ^ 6 + δ ^ 8); m0 * (m4 * m8 - m6 ^ 2) - m2 * (m2 * m8 - m4 * m6) + m4 * (m2 * m6 - m4 ^ 2) = -(16 * t₀ ^ 2 * δ ^ 2 * ((t₁ ^ 2 - t₀ ^ 2 + δ ^ 2) ^ 2 + 4 * t₀ ^ 2 * δ ^ 2) ^ 2) := by
  dsimp only
  ring

/-- Unmaskable Equatorial Rigidity: for t₀ ≠ 0 and ANY real mode t₁ ∈ ℝ, det H₃ ≥ 0 if and only if δ = 0. -/
theorem hybrid_real_plus_offline_pair_hankel_3x3_nonneg_iff_equatorial {t₁ t₀ δ : ℝ} (ht₀ : t₀ ≠ 0) :
    let m0 := (3 : ℝ); let m2 := t₁ ^ 2 + 2 * (t₀ ^ 2 - δ ^ 2); let m4 := t₁ ^ 4 + 2 * (t₀ ^ 4 - 6 * t₀ ^ 2 * δ ^ 2 + δ ^ 4); let m6 := t₁ ^ 6 + 2 * (t₀ ^ 6 - 15 * t₀ ^ 4 * δ ^ 2 + 15 * t₀ ^ 2 * δ ^ 4 - δ ^ 6); let m8 := t₁ ^ 8 + 2 * (t₀ ^ 8 - 28 * t₀ ^ 6 * δ ^ 2 + 70 * t₀ ^ 4 * δ ^ 4 - 28 * t₀ ^ 2 * δ ^ 6 + δ ^ 8); 0 ≤ m0 * (m4 * m8 - m6 ^ 2) - m2 * (m2 * m8 - m4 * m6) + m4 * (m2 * m6 - m4 ^ 2) ↔ δ = 0 := by
  dsimp only
  rw [hybrid_real_plus_offline_pair_hankel_3x3_exact_identity t₁ t₀ δ]
  constructor
  · intro h
    by_contra hδ
    have ht2 : 0 < t₀ ^ 2 := sq_pos_of_ne_zero ht₀
    have hd2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
    have hinner : 0 < (t₁ ^ 2 - t₀ ^ 2 + δ ^ 2) ^ 2 + 4 * t₀ ^ 2 * δ ^ 2 := by
      nlinarith [sq_nonneg (t₁ ^ 2 - t₀ ^ 2 + δ ^ 2)]
    have hpos : 0 < 16 * t₀ ^ 2 * δ ^ 2 * ((t₁ ^ 2 - t₀ ^ 2 + δ ^ 2) ^ 2 + 4 * t₀ ^ 2 * δ ^ 2) ^ 2 := by
      positivity
    linarith
  · intro hδ
    rw [hδ]; norm_num

end PastFutureAlgebra
