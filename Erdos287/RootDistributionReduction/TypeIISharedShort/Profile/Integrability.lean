import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Mellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

theorem typeIISharedMellinKernel_joint_continuous (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (M a j h : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      typeIISharedMellinKernel r g₁ g₂ M a j h q.1 q.2.1 q.2.2) := by
  have hPK : Continuous (fun p : ℝ × ℝ => productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2) := by
    unfold productWindowMellinKernel physicalLogPhase
    fun_prop
  have hmap : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      (2 * Real.pi * (q.1.1 - q.1.2), a * q.2.2)) := by fun_prop
  have hFT₀ := (twistedSchwartzPhi_fourier_joint_continuous r).comp hmap
  have hFT : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (q.1.1 - q.1.2)))) (a * q.2.2)) := by
    simpa only [Function.comp_def] using hFT₀
  have hOut : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => typeIISharedExp (-h * q.2.1)) := by
    unfold typeIISharedExp
    fun_prop
  have hIn : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => typeIISharedExp (j * q.2.1 * q.2.2)) := by
    unfold typeIISharedExp
    fun_prop
  exact (hPK.comp continuous_fst).mul (hOut.mul ((continuous_const.mul hFT).mul hIn))

theorem typeIISharedMellinKernel_joint_integrable (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (j h U : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      typeIISharedMellinKernel DICutoff.order g₁ g₂ M (M * t / C) j h q.1 q.2.1 q.2.2)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hCmax := (hCmin.trans_le hC).trans_le hCC
  have hW := (typeIFirstJointMellinWeight_integrable g₁ g₂).const_mul (fixedSourceConstant ^ 2)
  have hz : Integrable (fun _z : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 U)) := integrable_const 1
  have hv := typeIISharedBoxEnvelope_integrable (Cmin := Cmin) 1 hM hT hCmax
  apply (hW.mul_prod (hz.mul_prod hv)).mono'
    (typeIISharedMellinKernel_joint_continuous DICutoff.order g₁ g₂ M (M * t / C) j h).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => by
    simpa only [one_mul] using typeIISharedMellinKernel_box_envelope g₁ g₂ hM hT hCmin
      hC hCC ht htt j h q.2.1 q.2.2 q.1

theorem typeIISharedMellinKernel_section_integrable (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    (M : ℝ) {a : ℝ} (ha : a ≠ 0) (j h U : ℝ) (p : ℝ × ℝ) :
    Integrable (fun q : ℝ × ℝ => typeIISharedMellinKernel r g₁ g₂ M a j h p q.1 q.2)
      ((volume.restrict (Ioc 0 U)).prod volume) :=
  (typeIISharedDoubleKernel_integrable (twistedSchwartzPhi r (2 * Real.pi * (p.1 - p.2)))
    ha j h U).const_mul _

end
end Erdos287.PairPrimeMoment
