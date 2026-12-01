import Erdos287.DIBilinear.FullBandBound
import Erdos287.KuznetsovRadial.SameSignPositiveMultiplier
import Erdos287.SpectralResolution.MatrixDominatedLimit

/-! A continuous representative of the original full positive multiplier on the good band. -/

namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def completeSameSignProfile {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) : C(spectrum ℝ (bandLaplacian hN U), ℂ) :=
  sameSignRegularProfile hN U g hY + sameSignExceptionalProfile hN U g hY -
    ContinuousMap.const _ (sameSignTransform g.physical 0)

lemma completeSameSignProfile_regular {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN U))
    (hr : 1 / 4 ≤ r.val) :
    completeSameSignProfile hN U g hY r = sameSignRegularProfile hN U g hY r := by
  have he : Real.sqrt (1 / 4 - r.val) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  have hp : sameSignExceptionalProfile hN U g hY r = sameSignTransform g.physical 0 := by
    change sameSignTransform g.physical
      (((min (7 / 64 : ℝ) (Real.sqrt (1 / 4 - r.val)) : ℝ) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * min (7 / 64) (Real.sqrt (1 / 4 - r.val))) : ℂ) = _
    rw [he]
    norm_num
  change sameSignRegularProfile hN U g hY r + sameSignExceptionalProfile hN U g hY r -
    sameSignTransform g.physical 0 = _
  rw [hp, add_sub_cancel_right]

lemma completeSameSignProfile_exceptional {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN U))
    (hr : r.val ≤ 1 / 4) :
    completeSameSignProfile hN U g hY r = sameSignExceptionalProfile hN U g hY r := by
  have he : Real.sqrt (r.val - 1 / 4) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  have hp : sameSignRegularProfile hN U g hY r = sameSignTransform g.physical 0 := by
    change sameSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) = _
    rw [he]
    simp
  change sameSignRegularProfile hN U g hY r + sameSignExceptionalProfile hN U g hY r -
    sameSignTransform g.physical 0 = _
  rw [hp]
  ring

lemma completeSameSignProfile_eq_native {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN U))
    (hr : r.val ∈ Icc SingleExchange.lowerExceptionalEdge U) :
    completeSameSignProfile hN U g hY r = sameSignPositiveMultiplier g r.val := by
  by_cases hreg : 1 / 4 ≤ r.val
  · rw [completeSameSignProfile_regular hN U g hY r hreg,
      sameSignPositiveMultiplier, if_pos hreg]
    rfl
  · have he : r.val ∈ exceptionalSpectralBand := ⟨hr.1, (lt_of_not_ge hreg).le⟩
    rw [completeSameSignProfile_exceptional hN U g hY r he.2,
      sameSignExceptionalProfile_apply hN U g hY r he, sameSignPositiveMultiplier, if_neg hreg]

theorem native_pairing_eq_completeProfile {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hgapI : SingleExchange.RadialGap hN U I hn0) (hgapJ : SingleExchange.RadialGap hN U J hm0)
    (x y : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0)) :
    spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (fun r => sameSignPositiveMultiplier g r.val) x y =
    inner ℂ x (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (completeSameSignProfile hN U g hY) y) := by
  rw [complexContinuousCalculus_pairing_spectrum]
  apply spectrumMatrixSpectralIntegral_congr_ae_pair
  · rw [hmu]
    filter_upwards [SingleExchange.bandCoefficientVector_scalar_support hN U I a hn0 hgapI] with r hr
    exact (completeSameSignProfile_eq_native hN U g hY r hr).symm
  · rw [hnu]
    filter_upwards [SingleExchange.bandCoefficientVector_scalar_support hN U J b hm0 hgapJ] with r hr
    exact (completeSameSignProfile_eq_native hN U g hY r hr).symm

end
end Erdos287.DIBilinear
