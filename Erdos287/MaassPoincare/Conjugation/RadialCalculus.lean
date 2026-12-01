import Erdos287.MaassPoincare.Conjugation.RealCalculus
import Erdos287.KuznetsovRadial.CauchyFactorization

namespace Erdos287.MaassPoincare.Conjugation

noncomputable section

open KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma radialCoefficient_realLinear (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (J : H →L[ℝ] H) (hMJ : ∀ u, M (J u) = J (M u)) {a : ℝ} (ha : 0 < a) (u v : H) :
    radialCoefficient M hM a ha (J u) (J v) = J (radialCoefficient M hM a ha u v) := by
  have hc (f : C(spectrum ℝ M, ℝ)) (w : H) : cfcHom hM f (J w) = J (cfcHom hM f w) :=
    cfcHom_realLinear M hM J hMJ f w
  unfold radialCoefficient physicalKOperator physicalKFirstOperator
  rw [hc, hc, ← map_add, hc]

end

end Erdos287.MaassPoincare.Conjugation
