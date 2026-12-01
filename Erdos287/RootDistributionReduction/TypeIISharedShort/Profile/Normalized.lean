import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.OuterColumn
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Budget
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.NormalizeScalar

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

def typeIISharedProfileWeight (g₁ g₂ : 𝓢(ℝ, ℂ)) (M T Cmin Cmax : ℝ)
    (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  fixedSourceConstant ^ 2 * typeIFirstJointMellinWeight g₁ g₂ p.1 p.2 *
    typeIISharedBoxEnvelope 1 M T Cmin Cmax v

def typeIISharedOuterAmplitude (g₁ g₂ : 𝓢(ℝ, ℂ)) (M T Cmin Cmax C t : ℝ)
    (m : ℕ) (p : ℝ × ℝ) (z v : ℝ) : ℂ :=
  typeIISharedOuterProfile DICutoff.order g₁ g₂ M (M * t / C) m p z v /
    (typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax p v : ℂ)

theorem typeIISharedProfileWeight_nonneg (g₁ g₂ : 𝓢(ℝ, ℂ)) {M T Cmin Cmax : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (p : ℝ × ℝ) (v : ℝ) :
    0 ≤ typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax p v := by
  unfold typeIISharedProfileWeight typeIFirstJointMellinWeight typeIISharedBoxEnvelope typeIISharedProfileEnvelope
  positivity

theorem typeIISharedOuterAmplitude_norm (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (m : ℕ) (p : ℝ × ℝ) (z v : ℝ) :
    ‖typeIISharedOuterAmplitude g₁ g₂ M T Cmin Cmax C t m p z v‖ ≤ 1 :=
  typeIIShared_normalize_norm _ _ (typeIISharedProfileWeight_nonneg g₁ g₂ hM hT hCmin p v)
    (typeIISharedOuterProfile_box_envelope g₁ g₂ hM hT hCmin hC hCC ht htt m p z v)

theorem typeIISharedOuterProfile_factor (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (m : ℕ) (p : ℝ × ℝ) (z v : ℝ) :
    typeIISharedOuterProfile DICutoff.order g₁ g₂ M (M * t / C) m p z v =
      (typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax p v : ℂ) *
        typeIISharedOuterAmplitude g₁ g₂ M T Cmin Cmax C t m p z v :=
  typeIIShared_normalize_factor _ _ (typeIISharedProfileWeight_nonneg g₁ g₂ hM hT hCmin p v)
    (typeIISharedOuterProfile_box_envelope g₁ g₂ hM hT hCmin hC hCC ht htt m p z v)

theorem typeIISharedProfileWeight_integrable (g₁ g₂ : 𝓢(ℝ, ℂ)) {M T Cmin Cmax : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmax : 0 < Cmax) (U : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax q.1 q.2.2)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hW := (typeIFirstJointMellinWeight_integrable g₁ g₂).const_mul (fixedSourceConstant ^ 2)
  have hz : Integrable (fun _z : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 U)) := integrable_const 1
  have hv := typeIISharedBoxEnvelope_integrable (Cmin := Cmin) 1 hM hT hCmax
  simpa only [typeIISharedProfileWeight, one_mul] using hW.mul_prod (hz.mul_prod hv)

theorem typeIISharedProfileWeight_mass (g₁ g₂ : 𝓢(ℝ, ℂ)) {M T Cmin Cmax U : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (hCmax : 0 < Cmax)
    (hratio : Cmax ≤ 16 * Cmin) (hU : 0 ≤ U) :
    (∫ q : (ℝ × ℝ) × (ℝ × ℝ), typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax q.1 q.2.2
      ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume))) ≤
      U * typeIISharedMellinMass g₁ g₂ := by
  let W : ℝ × ℝ → ℝ := fun p => fixedSourceConstant ^ 2 * typeIFirstJointMellinWeight g₁ g₂ p.1 p.2
  let E : ℝ → ℝ := typeIISharedBoxEnvelope 1 M T Cmin Cmax
  have hW0 : 0 ≤ ∫ p : ℝ × ℝ, W p ∂(volume.prod volume) :=
    integral_nonneg (fun p => by dsimp [W, typeIFirstJointMellinWeight]; positivity)
  have hz : (∫ z in Ioc 0 U, (1 : ℝ)) = U := by simp [hU]
  have hE : (∫ v : ℝ, E v) ≤ 128 := by
    simpa only [mul_one] using typeIISharedBoxEnvelope_integral
      (by norm_num : (0 : ℝ) ≤ 1) hM hT hCmin hCmax hratio
  calc
    _ = ∫ q : (ℝ × ℝ) × (ℝ × ℝ), W q.1 * ((1 : ℝ) * E q.2.2)
        ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
      simp only [typeIISharedProfileWeight, W, E, one_mul]
    _ = (∫ p : ℝ × ℝ, W p ∂(volume.prod volume)) *
        ((∫ z in Ioc 0 U, (1 : ℝ)) * ∫ v : ℝ, E v) := by
      rw [integral_prod_mul (μ := volume.prod volume)
        (ν := (volume.restrict (Ioc 0 U)).prod volume) W (fun q : ℝ × ℝ => (1 : ℝ) * E q.2),
        integral_prod_mul (μ := volume.restrict (Ioc 0 U)) (ν := volume) (fun _z : ℝ => (1 : ℝ)) E]
    _ ≤ (∫ p : ℝ × ℝ, W p ∂(volume.prod volume)) * (U * 128) := by
      rw [hz]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hU) hW0
    _ = _ := by dsimp only [W, typeIISharedMellinMass]; rw [integral_const_mul]; ring

end
end Erdos287.PairPrimeMoment
