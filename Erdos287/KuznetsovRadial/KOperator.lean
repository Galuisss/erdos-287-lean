import Erdos287.KuznetsovRadial.WhittakerProfile
import Erdos287.KuznetsovRadial.BandSupport
import Erdos287.KuznetsovRadial.VectorODE

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual spectral coordinate of a bounded self-adjoint operator. -/
def operatorCoordinate (M : H →L[ℂ] H) : C(spectrum ℝ M, ℝ) :=
  (ContinuousMap.id ℝ).restrict (spectrum ℝ M)

/-- The genuine physical K operator, defined by continuous functional calculus of the actual
bounded operator and the native Bochner K spectral profile. -/
def physicalKOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) hM (whittakerProfile (operatorCoordinate M) a y)

def physicalKFirstOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) hM (whittakerFirstProfile (operatorCoordinate M) a y)

def physicalKSecondOperator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) : H →L[ℂ] H :=
  cfcHom (R := ℝ) hM (whittakerSecondProfile (operatorCoordinate M) a y)

/-- Strong operator-norm differentiation of the genuine physical K functional calculus. -/
theorem physicalKOperator_hasDerivAt (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (physicalKOperator M hM a) (physicalKFirstOperator M hM a y) y :=
  (cfcL (R := ℝ) hM).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_whittakerProfile (operatorCoordinate M) ha hy)

theorem physicalKFirstOperator_hasDerivAt (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (physicalKFirstOperator M hM a) (physicalKSecondOperator M hM a y) y :=
  (cfcL (R := ℝ) hM).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_whittakerFirstProfile (operatorCoordinate M) ha hy)

/-- The exact genuine operator-valued radial K equation for the actual spectral parameter. -/
theorem physicalKOperator_equation (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    physicalKSecondOperator M hM a y = a ^ 2 • physicalKOperator M hM a y -
      (1 / y ^ 2 : ℝ) • (M * physicalKOperator M hM a y) := by
  unfold physicalKSecondOperator physicalKOperator
  rw [whittakerProfile_equation (operatorCoordinate M) ha hy, map_sub, map_smul, map_smul, map_mul]
  rw [show cfcHom (R := ℝ) hM (operatorCoordinate M) = M from cfcHom_id hM]

lemma physicalKOperator_commute (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) :
    Commute M (physicalKOperator M hM a y) := by
  have hh : cfcHom (R := ℝ) hM (operatorCoordinate M) * cfcHom (R := ℝ) hM (whittakerProfile (operatorCoordinate M) a y) =
      cfcHom (R := ℝ) hM (whittakerProfile (operatorCoordinate M) a y) * cfcHom (R := ℝ) hM (operatorCoordinate M) := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [commute_iff_eq]
  simpa only [operatorCoordinate, cfcHom_id, physicalKOperator] using hh

lemma physicalKFirstOperator_commute (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) :
    Commute M (physicalKFirstOperator M hM a y) := by
  have hh : cfcHom (R := ℝ) hM (operatorCoordinate M) * cfcHom (R := ℝ) hM (whittakerFirstProfile (operatorCoordinate M) a y) =
      cfcHom (R := ℝ) hM (whittakerFirstProfile (operatorCoordinate M) a y) * cfcHom (R := ℝ) hM (operatorCoordinate M) := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [commute_iff_eq]
  simpa only [operatorCoordinate, cfcHom_id, physicalKFirstOperator] using hh

lemma physicalKOperator_isSelfAdjoint (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (a y : ℝ) :
    IsSelfAdjoint (physicalKOperator M hM a y) :=
  SpectralResolution.real_cfcHom_isSelfAdjoint M hM _

/-- Uniform spectral-norm decay of the actual physical K operator. -/
theorem physicalKOperator_decay (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖physicalKOperator M hM a y‖) atTop (𝓝 0) := by
  have hn (y : ℝ) : ‖physicalKOperator M hM a y‖ =
      ‖whittakerProfile (operatorCoordinate M) a y‖ :=
    norm_cfcHom M _ hM
  simp_rw [hn]
  exact tendsto_mul_norm_whittakerProfile (operatorCoordinate M) ha

theorem physicalKFirstOperator_decay (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => y * ‖physicalKFirstOperator M hM a y‖) atTop (𝓝 0) := by
  have hn (y : ℝ) : ‖physicalKFirstOperator M hM a y‖ =
      ‖whittakerFirstProfile (operatorCoordinate M) a y‖ :=
    norm_cfcHom M _ hM
  simp_rw [hn]
  exact tendsto_mul_norm_whittakerFirstProfile (operatorCoordinate M) ha

omit [CompleteSpace H] in
/-- The real derivative rule for applying a genuinely complex-linear operator-valued curve. -/
lemma hasDerivAt_complexOperator_apply {F : ℝ → H →L[ℂ] H} {F' : H →L[ℂ] H}
    {u : ℝ → H} {u' : H} {y : ℝ} (hF : HasDerivAt F F' y) (hu : HasDerivAt u u' y) :
    HasDerivAt (fun t => F t (u t)) (F' (u y) + F y u') y := by
  have hh := (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hF
  exact hh.clm_apply hu

end Erdos287.KuznetsovRadial
