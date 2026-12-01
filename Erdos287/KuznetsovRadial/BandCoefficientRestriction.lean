import Erdos287.KuznetsovRadial.BandRieszRestriction
import Erdos287.KuznetsovRadial.BandFactorization
import Erdos287.SpectralResolution.Composition

/-! Coherent actual Fourier coefficient vectors on every nested finite surface band. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma cfc_global_borel (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (F : C(ℝ, ℝ)) :
    cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
      (F.restrict (spectrum ℝ (boundedBorelCalculus R hR f))) =
      boundedBorelCalculus R hR (f.pullbackContinuous
        (F.restrict (Icc (-(f.bound : ℝ)) (f.bound : ℝ)))) := by
  have he : (F.restrict (Icc (-(f.bound : ℝ)) (f.bound : ℝ))).comp
      (borelSpectrumInclusion R hR f) = F.restrict (spectrum ℝ (boundedBorelCalculus R hR f)) := by
    ext r
    rfl
  simpa only [he] using (boundedBorelCalculus_continuous_comp R hR f
    (F.restrict (Icc (-(f.bound : ℝ)) (f.bound : ℝ)))).symm

theorem cfc_global_borel_projection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (F : C(ℝ, ℝ))
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (he : ∀ r ∈ s, f r = g r) :
    spectralProjection R hR s hs *
      cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR f))) =
      cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR g)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR g))) * spectralProjection R hR s hs := by
  rw [cfc_global_borel, cfc_global_borel, ← boundedBorelCalculus_indicator,
    ← boundedBorelCalculus_mul, ← boundedBorelCalculus_mul]
  apply boundedBorelCalculus_congr
  intro r
  by_cases hr : r ∈ s
  · simp only [BoundedBorelFunction.mul, BoundedBorelFunction.indicator, indicator_of_mem hr,
      one_mul, mul_one, BoundedBorelFunction.pullbackContinuous, ContinuousMap.restrict_apply]
    exact congrArg F (he r hr)
  · simp only [BoundedBorelFunction.mul, BoundedBorelFunction.indicator, indicator_of_notMem hr,
      zero_mul, mul_zero]

end Generic

def scalarWhittaker (a y : ℝ) (ha : 0 < a) (hy : 0 < y) : C(ℝ, ℝ) where
  toFun r := y ^ (1 / 2 : ℝ) * (BesselTransform.K (spectralOrder r) (a * y)).re
  continuous_toFun := continuous_const.mul (Complex.continuous_re.comp
    ((BesselConnection.differentiable_K_order (mul_pos ha hy)).continuous.comp spectralOrder_continuous))

def scalarWhittakerFirst (a y : ℝ) (ha : 0 < a) (hy : 0 < y) : C(ℝ, ℝ) where
  toFun r := y ^ (1 / 2 : ℝ) * ((1 / (2 * y)) *
    (BesselTransform.K (spectralOrder r) (a * y)).re +
      a * (BesselConnection.firstDerivative (spectralOrder r) (a * y)).re)
  continuous_toFun := continuous_const.mul ((continuous_const.mul (Complex.continuous_re.comp
    ((BesselConnection.differentiable_K_order (mul_pos ha hy)).continuous.comp spectralOrder_continuous))).add
      (continuous_const.mul (Complex.continuous_re.comp
        ((BesselConnection.differentiable_firstDerivative_order (mul_pos ha hy)).continuous.comp spectralOrder_continuous))))

lemma whittakerProfile_eq_scalar {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    whittakerProfile q a y = (scalarWhittaker a y ha hy).comp q := by
  ext r
  simp only [whittakerProfile, scalarWhittaker, ContinuousMap.smul_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul, kProfile_apply q (mul_pos ha hy)]

lemma whittakerFirstProfile_eq_scalar {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    whittakerFirstProfile q a y = (scalarWhittakerFirst a y ha hy).comp q := by
  ext r
  simp only [whittakerFirstProfile, scalarWhittakerFirst, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul,
    kProfile_apply q (mul_pos ha hy), kFirstProfile_apply q (mul_pos ha hy)]

def scalarCauchyDenominator (a : ℝ) (ha : 0 < a) : C(ℝ, ℝ) :=
  (scalarWhittaker a (radialBaseHeight a) ha (radialBaseHeight_pos ha)) ^ 2 +
    (scalarWhittakerFirst a (radialBaseHeight a) ha (radialBaseHeight_pos ha)) ^ 2

lemma cauchyDenominatorProfile_eq_scalar {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {a : ℝ} (ha : 0 < a) :
    cauchyDenominatorProfile q a = (scalarCauchyDenominator a ha).comp q := by
  rw [cauchyDenominatorProfile, whittakerProfile_eq_scalar q ha (radialBaseHeight_pos ha),
    whittakerFirstProfile_eq_scalar q ha (radialBaseHeight_pos ha)]
  rfl

lemma scalarCauchyDenominator_pos {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 < scalarCauchyDenominator a ha r := by
  have hh := cauchyDenominatorProfile_pos (ContinuousMap.const Unit r) ha ()
  rw [cauchyDenominatorProfile_eq_scalar _ ha] at hh
  exact hh

def scalarCauchyInverse (a : ℝ) (ha : 0 < a) : C(ℝ, ℝ) where
  toFun r := (scalarCauchyDenominator a ha r)⁻¹
  continuous_toFun := (scalarCauchyDenominator a ha).continuous.inv₀
    (fun r => (scalarCauchyDenominator_pos ha r).ne')

lemma cauchyInverseProfile_eq_scalar {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (q : C(K, ℝ)) {a : ℝ} (ha : 0 < a) :
    cauchyInverseProfile q a ha = (scalarCauchyInverse a ha).comp q := by
  ext r
  change (cauchyDenominatorProfile q a r)⁻¹ = (scalarCauchyDenominator a ha (q r))⁻¹
  rw [cauchyDenominatorProfile_eq_scalar q ha]
  rfl

def bandMomentFunction {N : ℕ} (hN : 0 < N) (T : ℝ) :
    BoundedBorelFunction (spectrum ℝ (surfaceResolvent hN)) :=
  (surfaceParameterFunction (spectralBandMoment T)).restrictSpectrum (surfaceResolvent hN)

theorem band_cfc_global_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (F : C(ℝ, ℝ)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc *
      cfcHom (R := ℝ) (bandLaplacian_isSelfAdjoint hN U)
        (F.restrict (spectrum ℝ (bandLaplacian hN U))) =
      cfcHom (R := ℝ) (bandLaplacian_isSelfAdjoint hN T)
        (F.restrict (spectrum ℝ (bandLaplacian hN T))) *
          surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  apply cfc_global_borel_projection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (bandMomentFunction hN U) (bandMomentFunction hN T) F
    {r | operatorParameter (r : ℝ) ∈ Icc 0 T}
    (measurableSet_Icc.preimage (operatorParameter_measurable.comp measurable_subtype_coe))
  intro r hr
  have hrt : operatorParameter (r : ℝ) ∈ Icc 0 T := hr
  have hru : operatorParameter (r : ℝ) ∈ Icc 0 U := ⟨hr.1, hr.2.trans hTU⟩
  simp only [bandMomentFunction, BoundedBorelFunction.restrictSpectrum, surfaceParameterFunction,
    spectralBandMoment, indicator_of_mem hrt, indicator_of_mem hru]

section Coefficients

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma radialCoefficient_eq_global (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {a : ℝ} (ha : 0 < a) (u v : H) :
    radialCoefficient M hM a ha u v =
      cfcHom (R := ℝ) hM ((scalarCauchyInverse a ha).restrict (spectrum ℝ M))
        (cfcHom (R := ℝ) hM ((scalarWhittaker a (radialBaseHeight a) ha
          (radialBaseHeight_pos ha)).restrict (spectrum ℝ M)) u +
        cfcHom (R := ℝ) hM ((scalarWhittakerFirst a (radialBaseHeight a) ha
          (radialBaseHeight_pos ha)).restrict (spectrum ℝ M)) v) := by
  rw [radialCoefficient, physicalKOperator, physicalKFirstOperator,
    cauchyInverseProfile_eq_scalar _ ha,
    whittakerProfile_eq_scalar _ ha (radialBaseHeight_pos ha),
    whittakerFirstProfile_eq_scalar _ ha (radialBaseHeight_pos ha)]
  rfl

theorem radialCoefficient_borel_projection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R))
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (he : ∀ r ∈ s, f r = g r)
    {a : ℝ} (ha : 0 < a) (u v : H) :
    spectralProjection R hR s hs
      (radialCoefficient (boundedBorelCalculus R hR f) (boundedBorelCalculus_isSelfAdjoint R hR f) a ha u v) =
      radialCoefficient (boundedBorelCalculus R hR g) (boundedBorelCalculus_isSelfAdjoint R hR g) a ha
        (spectralProjection R hR s hs u) (spectralProjection R hR s hs v) := by
  have hcomm (F : C(ℝ, ℝ)) (w : H) :
      spectralProjection R hR s hs
        (cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR f)
          (F.restrict (spectrum ℝ (boundedBorelCalculus R hR f))) w) =
      cfcHom (R := ℝ) (boundedBorelCalculus_isSelfAdjoint R hR g)
        (F.restrict (spectrum ℝ (boundedBorelCalculus R hR g))) (spectralProjection R hR s hs w) :=
    congrArg (fun A : H →L[ℂ] H => A w) (cfc_global_borel_projection R hR f g F s hs he)
  rw [radialCoefficient_eq_global, radialCoefficient_eq_global, hcomm, map_add, hcomm, hcomm]

end Coefficients

theorem bandRadialCoefficient_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialCoefficient hN U n hn) =
      bandRadialCoefficient hN T n hn := by
  have he (r : spectrum ℝ (surfaceResolvent hN))
      (hr : operatorParameter (r : ℝ) ∈ Icc 0 T) :
      bandMomentFunction hN U r = bandMomentFunction hN T r := by
    have hru : operatorParameter (r : ℝ) ∈ Icc 0 U := ⟨hr.1, hr.2.trans hTU⟩
    simp only [bandMomentFunction, BoundedBorelFunction.restrictSpectrum, surfaceParameterFunction,
      spectralBandMoment, indicator_of_mem hr, indicator_of_mem hru]
  have hh := radialCoefficient_borel_projection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (bandMomentFunction hN U) (bandMomentFunction hN T)
    {r | operatorParameter (r : ℝ) ∈ Icc 0 T}
    (measurableSet_Icc.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) he
    (bandFourierFrequency_pos hn)
    (bandRadialVector hN U n (radialBaseHeight (bandFourierFrequency n)))
    (bandRadialDerivativeVector hN U n (radialBaseHeight (bandFourierFrequency n)))
  change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialCoefficient hN U n hn) =
    radialCoefficient (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandFourierFrequency n) (bandFourierFrequency_pos hn)
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (bandRadialVector hN U n (radialBaseHeight (bandFourierFrequency n))))
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (bandRadialDerivativeVector hN U n (radialBaseHeight (bandFourierFrequency n)))) at hh
  simpa only [bandRadialCoefficient,
    bandRadialVector_nested hN hTU n (radialBaseHeight_pos (bandFourierFrequency_pos hn)),
    bandRadialDerivativeVector_nested hN hTU n (radialBaseHeight_pos (bandFourierFrequency_pos hn))] using hh

end

end Erdos287.KuznetsovRadial
