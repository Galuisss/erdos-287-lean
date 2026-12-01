import Erdos287.ClassicalDI.FirstPoisson.Profile
import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedSource

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open MeasureTheory
open Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

theorem profileBudget_twist (r L j : ℕ) (τ : ℝ) :
    profileBudget r L j τ = profileBudget r L j 0 * (1 + |τ|) ^ (j + L) := by
  simp only [profileBudget, eulerBudget, abs_zero, add_zero, one_pow, mul_one]
  ring

def mellinConstant (w j : ℕ) : ℝ :=
  (2 : ℝ) ^ (w + 1) * profileBudget DICutoff.order (w + 2) j 0 * Real.pi

theorem mellinConstant_nonneg (w j : ℕ) : 0 ≤ mellinConstant w j := by
  unfold mellinConstant profileBudget eulerBudget
  positivity

theorem firstDensity_weighted_naturalHeight (w j : ℕ)
    (hr : j + (w + 2) ≤ DICutoff.order + 1) (τ : ℝ)
    {Hnat H : ℝ} (hHnat : 0 < Hnat) (hH : 0 < H) :
    (∫ t : ℝ, (1 + |t|) ^ w *
      ‖typeIFirstMellinDensity DICutoff.order τ (H / Hnat) t‖) ≤
      mellinConstant w j * (1 + |τ|) ^ (j + (w + 2)) * (Hnat / H) ^ j := by
  have hB : 0 ≤ (2 : ℝ) ^ (w + 1) * profileBudget DICutoff.order (w + 2) j τ * Real.pi := by
    unfold profileBudget eulerBudget; positivity
  calc
    _ ≤ (2 : ℝ) ^ (w + 1) * profileBudget DICutoff.order (w + 2) j τ * Real.pi /
        (1 + |H / Hnat|) ^ j := firstDensity_weighted_l1_decay _ w j hr τ _
    _ ≤ (2 : ℝ) ^ (w + 1) * profileBudget DICutoff.order (w + 2) j τ * Real.pi /
        (H / Hnat) ^ j := by
      apply div_le_div_of_nonneg_left hB (pow_pos (div_pos hH hHnat) j)
      exact pow_le_pow_left₀ (div_nonneg hH.le hHnat.le)
        ((le_abs_self _).trans (by linarith [abs_nonneg (H / Hnat)])) j
    _ = _ := by
      rw [profileBudget_twist, div_pow]
      unfold mellinConstant
      simp only [div_pow]
      field_simp

theorem firstDensity_weighted12_transition (τ : ℝ) {Hnat H : ℝ}
    (hHnat : 0 < Hnat) (hH : 0 < H) :
    (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order τ (H / Hnat) t‖) ≤
      mellinConstant 12 2 * (1 + |τ|) ^ (16 : ℕ) * (Hnat / H) ^ (2 : ℕ) :=
  firstDensity_weighted_naturalHeight 12 2 (by norm_num [DICutoff.order]) τ hHnat hH

theorem firstDensity_weighted8_transition (τ : ℝ) {Hnat H : ℝ}
    (hHnat : 0 < Hnat) (hH : 0 < H) :
    (∫ t : ℝ, (1 + |t|) ^ (8 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order τ (H / Hnat) t‖) ≤
      mellinConstant 8 2 * (1 + |τ|) ^ (12 : ℕ) * (Hnat / H) ^ (2 : ℕ) :=
  firstDensity_weighted_naturalHeight 8 2 (by norm_num [DICutoff.order]) τ hHnat hH

theorem firstDensity_weighted_homogeneous (w j : ℕ)
    (hr : j + (w + 2) ≤ DICutoff.order + 1) (τ : ℝ) (z : ℂ)
    {Hnat H : ℝ} (hHnat : 0 < Hnat) (hH : 0 < H) :
    (∫ t : ℝ, (1 + |t|) ^ w *
      ‖z * typeIFirstMellinDensity DICutoff.order τ (H / Hnat) t‖) ≤
      ‖z‖ * (mellinConstant w j * (1 + |τ|) ^ (j + (w + 2)) * (Hnat / H) ^ j) := by
  have he : (fun t : ℝ ↦ (1 + |t|) ^ w *
      ‖z * typeIFirstMellinDensity DICutoff.order τ (H / Hnat) t‖) =
      fun t : ℝ ↦ ‖z‖ * ((1 + |t|) ^ w *
        ‖typeIFirstMellinDensity DICutoff.order τ (H / Hnat) t‖) := by
    funext t
    rw [norm_mul]
    ring
  rw [he, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (firstDensity_weighted_naturalHeight w j hr τ hHnat hH) (norm_nonneg _)

end
end Erdos287.ClassicalDI.FirstPoisson
