import Erdos287.ClassicalDI.TypeI.TransitionGain

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open MeasureTheory Erdos287.PairPrimeMoment

theorem firstNaturalGain_mono {Hnat Hcap H : ℝ}
    (hHnat : 0 ≤ Hnat) (hcap : Hnat ≤ Hcap) (hH : 0 < H) :
    firstNaturalGain Hnat H ≤ firstNaturalGain Hcap H := by
  apply min_le_min_left 1
  exact pow_le_pow_left₀ (div_nonneg hHnat hH.le)
    (div_le_div_of_nonneg_right hcap hH.le) 2

theorem firstDensity_l1_le_weighted12 (twist a : ℝ) :
    (∫ t : ℝ, ‖typeIFirstMellinDensity DICutoff.order twist a t‖) ≤
      ∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) * ‖typeIFirstMellinDensity DICutoff.order twist a t‖ := by
  apply integral_mono_ae (typeIFirstMellinDensity_integrable DICutoff.order twist a).norm
    (FirstPoisson.fourier_weighted_integrable (typeIFirstFourierSchwartz DICutoff.order twist a) 12)
  exact Filter.Eventually.of_forall fun t =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith only [abs_nonneg t]))

theorem firstDensity_l1_gain_exp (twist : ℝ) {a Hnat Hcap H : ℝ}
    (hHnat : 0 < Hnat) (hcap : Hnat ≤ Hcap) (hH : 0 < H) (ha : |a| = H / Hnat) :
    (∫ t : ℝ, ‖typeIFirstMellinDensity DICutoff.order twist a t‖) ≤
      Real.exp 1000000 * (1 + |twist|) ^ (16 : ℕ) * firstNaturalGain Hcap H :=
  (firstDensity_l1_le_weighted12 twist a).trans
    ((firstDensity_weighted12_naturalGain_exp twist hHnat hH ha).trans
      (mul_le_mul_of_nonneg_left (firstNaturalGain_mono hHnat.le hcap hH) (by positivity)))

end
end Erdos287.ClassicalDI.TypeI
