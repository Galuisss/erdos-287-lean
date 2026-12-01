module

public import Erdos287.SpectralProbe.CuspBandMeasure
public import Erdos287.SpectralResolution.ComplexCommuting

/-! True native band multipliers commute with the actual normalized-cusp unitary. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma band_complexContinuousCalculus_unitary {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (T : ℝ) (hM : IsSelfAdjoint (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)))
    (f : C(spectrum ℝ (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)), ℂ))
    (z : Lp ℂ 2 (quotientArea (u * v))) :
    complexContinuousCalculus (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM f
      (CuspTransport.unitary w hu z) =
    CuspTransport.unitary w hu
      (complexContinuousCalculus (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM f z) := by
  let M := surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)
  let V := CuspTransport.unitaryOperator w hu
  have hc : Commute M V := by
    change M * V = V * M
    apply ContinuousLinearMap.ext
    intro z
    change surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T) (CuspTransport.unitary w hu z) =
      CuspTransport.unitary w hu (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T) z)
    exact CuspTransport.surfaceBorelCalculus_unitary w hu hv (spectralBandMoment T) z
  have hf : Commute (complexContinuousCalculus M hM f) V := complexContinuousCalculus_commute M hM V hc f
  have hh := congrArg (fun A : Lp ℂ 2 (quotientArea (u * v)) →L[ℂ] Lp ℂ 2 (quotientArea (u * v)) => A z) hf.eq
  exact hh

end
end Erdos287.SpectralProbe
