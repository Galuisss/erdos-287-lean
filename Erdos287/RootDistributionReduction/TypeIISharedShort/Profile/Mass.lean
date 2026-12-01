import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Integrability

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

theorem typeIISharedMellinKernel_mass (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t U : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (hratio : Cmax ≤ 16 * Cmin) (hU : 0 ≤ U) (j h : ℝ) :
    (∫ q : (ℝ × ℝ) × (ℝ × ℝ),
      ‖typeIISharedMellinKernel DICutoff.order g₁ g₂ M (M * t / C) j h q.1 q.2.1 q.2.2‖
        ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume))) ≤
      128 * U * fixedSourceConstant ^ 2 *
        ∫ p : ℝ × ℝ, typeIFirstJointMellinWeight g₁ g₂ p.1 p.2 ∂(volume.prod volume) := by
  have hCmax := (hCmin.trans_le hC).trans_le hCC
  let W : ℝ × ℝ → ℝ := fun p => fixedSourceConstant ^ 2 * typeIFirstJointMellinWeight g₁ g₂ p.1 p.2
  let E : ℝ → ℝ := typeIISharedBoxEnvelope 1 M T Cmin Cmax
  have hW : Integrable W (volume.prod volume) := (typeIFirstJointMellinWeight_integrable g₁ g₂).const_mul _
  have hz : Integrable (fun _z : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 U)) := integrable_const 1
  have hE : Integrable E := typeIISharedBoxEnvelope_integrable _ hM hT hCmax
  have hW0 : 0 ≤ ∫ p : ℝ × ℝ, W p ∂(volume.prod volume) :=
    integral_nonneg (fun p => by dsimp [W, typeIFirstJointMellinWeight]; positivity)
  have hzmass : (∫ z in Ioc 0 U, (1 : ℝ)) = U := by
    simp [Real.volume_Ioc, hU]
  have hEmass : (∫ v : ℝ, E v) ≤ 128 := by
    simpa only [mul_one] using typeIISharedBoxEnvelope_integral
      (by norm_num : (0 : ℝ) ≤ 1) hM hT hCmin hCmax hratio
  calc
    _ ≤ ∫ q : (ℝ × ℝ) × (ℝ × ℝ), W q.1 * ((1 : ℝ) * E q.2.2)
        ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
      apply integral_mono (typeIISharedMellinKernel_joint_integrable g₁ g₂ hM hT hCmin hC hCC ht htt j h U).norm
        (hW.mul_prod (hz.mul_prod hE))
      intro q
      simpa only [W, E, one_mul] using typeIISharedMellinKernel_box_envelope g₁ g₂
        hM hT hCmin hC hCC ht htt j h q.2.1 q.2.2 q.1
    _ = (∫ p : ℝ × ℝ, W p ∂(volume.prod volume)) *
        ((∫ z in Ioc 0 U, (1 : ℝ)) * ∫ v : ℝ, E v) := by
      rw [integral_prod_mul (μ := volume.prod volume)
        (ν := (volume.restrict (Ioc 0 U)).prod volume) W (fun q : ℝ × ℝ => (1 : ℝ) * E q.2),
        integral_prod_mul (μ := volume.restrict (Ioc 0 U)) (ν := volume) (fun _z : ℝ => (1 : ℝ)) E]
    _ ≤ (∫ p : ℝ × ℝ, W p ∂(volume.prod volume)) * (U * 128) := by
      rw [hzmass]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEmass hU) hW0
    _ = _ := by dsimp only [W]; rw [integral_const_mul]; ring

end
end Erdos287.PairPrimeMoment
