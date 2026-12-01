import Erdos287.SpectralProbe.ExceptionalEnvelope

/-! Actual growth-scale transport of the eighteen-window Mellin-twist spectral envelope. -/

namespace Erdos287.SpectralProbe

noncomputable section

open Set

set_option backward.isDefEq.respectTransparency false

lemma exceptionalDyadicTwistSup_nonneg {C : ℝ} (hC : 0 < C) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    0 ≤ exceptionalDyadicTwistSup C U Y I a hn0 := by
  have hh := exceptionalRealMean_le_twistSup hC U hU I a hP hY hn0 hnP (0 : Fin 18) 0
  exact (exceptionalRealMean_nonneg _ U hY.le I (spectralTwist a 0) hn0).trans hh

/-- This is the genuine PVM growth comparison, with the real Mellin twists and all eighteen levels. -/
theorem exceptionalDyadicTwistSup_scale {C : ℝ} (hC : 0 < C) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y Z : ℝ} (hP : 0 < P) (hY : 0 < Y) (hZ : 0 < Z)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    exceptionalDyadicTwistSup C U Z I a hn0 ≤
      (max 1 (Z / Y)) ^ (7 / 32 : ℝ) * exceptionalDyadicTwistSup C U Y I a hn0 := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨⟨i, t⟩, rfl⟩
  apply (exceptionalRealMean_scale ((2 : ℝ) ^ i.val * C) U hY hZ I (spectralTwist a t) hn0).trans
  exact mul_le_mul_of_nonneg_left
    (exceptionalRealMean_le_twistSup hC U hU I a hP hY hn0 hnP i t)
    (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)

end
end Erdos287.SpectralProbe
