import Erdos287.DITail.Physical
import Erdos287.DIThreshold

namespace Erdos287.DITail

noncomputable section
open Finset
open scoped SchwartzMap FourierTransform

/-- The fixed cutoff's actual Poisson tail is negligible at the project's explicit starting point. -/
theorem fixed_tail_bound {X D C U V W : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    (hD : 1 ≤ D) (hDX : D ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hU : 1 ≤ U) (hUX : U ≤ X) (hV : 1 ≤ V) (hVX : V ≤ X)
    (hW : 1 ≤ W) (hWX : W ≤ X) (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C Us Vs F Cs B - ∑ h ∈ DIPoisson.finiteFrequencies ⌊height X V C D⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C Us Vs F Cs B h‖ ≤
      X ^ (-90 : ℝ) * Real.sqrt (coefficientMass Us Vs F B) := by
  have hX0 := pos_of_M26_quarter_le hX
  have hX1 : 1 ≤ X := (one_le_log_of_M26_quarter_le hX).trans (Real.log_le_self hX0.le)
  have hr : 2 ≤ DICutoff.order := by unfold DICutoff.order; norm_num
  have hA := DIThreshold.cutoff_constant_le_M26 hX
    (j := DICutoff.order) (show DICutoff.order ≤ 10 ^ 20 from le_refl _)
  have hpay := DIThreshold.tail_power_budget_M26 hX
    (j := DICutoff.order) (show 10 ^ 20 ≤ DICutoff.order from le_refl _) hA
  have he : 6 - omega * (DICutoff.order : ℝ) =
      6 - (DICutoff.order : ℝ) / (10 : ℝ) ^ 18 := by unfold omega; ring
  have hpay' : (100000 : ℝ) * (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order *
      X ^ (6 - omega * DICutoff.order) ≤ X ^ (-90 : ℝ) := by
    simpa only [he, show (10 : ℝ) ^ 5 = 100000 by norm_num] using hpay
  exact (physical_tail_bound DICutoff.order hr hX1 hD hDX hC hCX hU hUX hV hVX hW hWX
    Us Vs Cs F hUs hVs hCs hF B).trans
      (mul_le_mul_of_nonneg_right hpay' (Real.sqrt_nonneg _))

end

end Erdos287.DITail
