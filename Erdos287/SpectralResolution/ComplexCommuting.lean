module

public import Erdos287.SpectralResolution.SpectrumComplex
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Commutation of the actual complex continuous calculus with bounded symmetries. -/

@[expose] public section

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complexContinuousCalculus_commute (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (T : H →L[ℂ] H) (hT : Commute R T) (f : C(spectrum ℝ R, ℂ)) :
    Commute (complexContinuousCalculus R hR f) T := by
  have hre := IsSelfAdjoint.commute_cfcHom hR hR hT (continuousRealPart f)
  have him := IsSelfAdjoint.commute_cfcHom hR hR hT (continuousImaginaryPart f)
  exact hre.add_left (him.smul_left Complex.I)

end Erdos287.SpectralResolution
