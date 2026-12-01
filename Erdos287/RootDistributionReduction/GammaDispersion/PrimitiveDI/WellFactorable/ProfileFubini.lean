import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonFullProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set
open scoped Classical SchwartzMap FourierTransform

theorem sharedShort_translated_masked_profile_integrable (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M T Cmin Cmax C t : ℝ} (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ C) (hCC : C ≤ Cmax) (ht : T ≤ |t|) (htt : |t| ≤ 2 * T)
    (mask : ℕ → ℕ → Prop) (β γ : ℕ → ℂ) (m n : ℕ) (δ j h U : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      typeIISharedTranslatedMellinKernel DICutoff.order g₁ g₂ δ M (M * t / C) j h q.1 q.2.1 q.2.2 *
        maskedMellinMatrix mask β γ q.1.1 q.1.2 m n)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have hK := typeIIShared_masked_kernel_integrable g₁ g₂ hM hT hCmin hC hCC ht htt mask β γ m n j h U
  have hphase : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      typeIISharedExp (δ * (M * t / C * q.2.2))) := by
    unfold typeIISharedExp
    fun_prop
  have hh := hK.mul_bdd hphase.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q ↦ (typeIISharedExp_norm _).le)
  convert hh using 1
  funext q
  unfold typeIISharedTranslatedMellinKernel
  ring

theorem sharedWFFullProfileIntegrand_joint_integrable
    (Δ q₁ q₂ r₁ r₂ s m n J t : ℕ) [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero m]
    (a b₁ b₂ base h : ℤ) (r : ℕ) {M C w L R : ℝ}
    (hM : 0 < M) (hC : 0 < C) (ht : 0 < t) (U : ℝ)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (β γ : ℕ → ℂ) :
    Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      sharedWFFullProfileIntegrand Δ q₁ q₂ r₁ r₂ s m n J t a b₁ b₂ base h DICutoff.order r M C
        hw hL hR β γ q.1 q.2.1 q.2.2)
      ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have habs : |(t : ℝ)| = t := abs_of_pos htR
  have hK := sharedShort_translated_masked_profile_integrable
    (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
    hM htR hC le_rfl le_rfl (by rw [habs]) (by rw [habs]; linarith only [htR])
    (fun _ _ ↦ True) β γ m n ((a : ℝ) / ((J : ℝ) * M * m)) ((m : ℝ) - n) h U
  exact (hK.mul_const _).mul_const _

theorem sharedShort_profile_integral_eq_product
    (F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (U : ℝ)
    (hF : Integrable F ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume))) :
    (∫ q : (ℝ × ℝ) × (ℝ × ℝ), F q
      ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume))) =
      ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ, F (p, (x, v))) ∂(volume.prod volume) := by
  rw [integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with p hp
  exact integral_prod _ hp

theorem sharedShort_profile_sum_integral {ι : Type*} (I : Finset ι)
    (F : ι → (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (U : ℝ)
    (hF : ∀ i ∈ I, Integrable (F i) ((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume))) :
    (∑ i ∈ I, ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ, F i (p, (x, v))) ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ, (∫ x in Ioc 0 U, ∫ v : ℝ, ∑ i ∈ I, F i (p, (x, v))) ∂(volume.prod volume) := by
  calc
    _ = ∑ i ∈ I, ∫ q : (ℝ × ℝ) × (ℝ × ℝ), F i q
        ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
      apply sum_congr rfl
      intro i hi
      exact (sharedShort_profile_integral_eq_product (F i) U (hF i hi)).symm
    _ = ∫ q : (ℝ × ℝ) × (ℝ × ℝ), ∑ i ∈ I, F i q
        ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) :=
      (integral_finset_sum I hF).symm
    _ = _ := sharedShort_profile_integral_eq_product _ U (integrable_finset_sum I hF)

end
end Erdos287.PairPrimeMoment
