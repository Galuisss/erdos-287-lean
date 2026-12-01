import Erdos287.KuznetsovRadial.DIInverse
import Erdos287.SpectralProbe.OppositeProfile

/-! The exact native Gram inverse of the project's actual DI opposite-sign multiplier. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution SpectralProbe MaassPoincare BesselTransform
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem diTestProfile_eq_oppositeRegularProfile {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    diTestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical =
      (Real.pi / 2 : ℝ) • oppositeRegularProfile hN U g := by
  have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
  have hcut (P : ℝ) (hP : g.physical P ≠ 0) : Real.exp (-10) / Y ≤ P ∧ P ≤ Real.exp 10 / Y :=
    ⟨(logTest_physical_support g hY hP).1, (logTest_physical_support g hY hP).2.1⟩
  rw [diTestProfile, kTestProfile_eq_nativeProbeProfile _ (logTest_physical_continuous g hY) hl hcut]
  change (2 : ℝ) • nativeProbeProfile (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest g) =
    (Real.pi / 2 : ℝ) • ((4 / Real.pi : ℂ) •
      nativeProbeProfile (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest g))
  ext r
  simp only [ContinuousMap.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  field_simp
  <;> ring

theorem complexCFC_diTestProfile_eq_opposite {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (diTestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical) =
      (Real.pi / 2 : ℝ) • complexContinuousCalculus (bandLaplacian hN U)
        (bandLaplacian_isSelfAdjoint hN U) (oppositeRegularProfile hN U g) := by
  rw [diTestProfile_eq_oppositeRegularProfile hN U g hY]
  change complexCFCRealMap (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    ((Real.pi / 2 : ℝ) • oppositeRegularProfile hN U g) = _
  rw [map_smul]
  rfl

/-- The actual opposite-sign DI spectral multiplier is the genuine two-height native Gram
inverse, on arbitrary actual surface vectors at every finite spectral band. -/
theorem opposite_profile_native_gram_inverse {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (oppositeRegularProfile hN U g) v) =
        (2 / Real.pi ^ 2 : ℝ) • ∫ P in Ioi (0 : ℝ),
          inverseDIGramIntegrand (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
            g.physical u v P := by
  have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
  have hcut (P : ℝ) (hP : g.physical P ≠ 0) : Real.exp (-10) / Y ≤ P ∧ P ≤ Real.exp 10 / Y :=
    ⟨(logTest_physical_support g hY hP).1, (logTest_physical_support g hY hP).2.1⟩
  have h := inverse_DI_gram (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (logTest_physical_continuous g hY) hl hcut u v
  have hInner (r : ℝ) (A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) :
      inner ℂ u ((r • A) v) = r • inner ℂ u (A v) :=
    (innerSL ℂ u).map_smul_of_tower r (A v)
  rw [complexCFC_diTestProfile_eq_opposite hN U g hY, hInner] at h
  have hh := congrArg (fun z : ℂ => (2 / Real.pi : ℝ) • z) h
  rw [smul_smul, smul_smul,
    show (2 / Real.pi) * (1 / Real.pi) = 2 / Real.pi ^ 2 by field_simp,
    show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp, one_smul] at hh
  exact hh.symm

end

end Erdos287.KuznetsovRadial
