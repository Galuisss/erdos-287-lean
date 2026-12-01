import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.WFColumn

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 theorem finite_two_key_fibre_sum {ι : Type*} (S : Finset ι) (v : ι → ℕ) (w : ι → ℤ)
    (b : ι → ℂ) (K : ℕ → ℤ → ℂ) :
    (∑ p ∈ S, b p * K (v p) (w p)) =
      ∑ V ∈ S.image v, ∑ W ∈ S.image w,
        (∑ p ∈ S.filter (fun p ↦ v p = V ∧ w p = W), b p) * K V W := by
  classical
  have hv : ∀ p ∈ S, v p ∈ S.image v := fun p hp ↦ mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hv (fun p ↦ b p * K (v p) (w p))]
  apply sum_congr rfl
  intro V hV
  have hw : ∀ p ∈ S.filter (fun p ↦ v p = V), w p ∈ S.image w :=
    fun p hp ↦ mem_image_of_mem _ (mem_filter.mp hp).1
  rw [← sum_fiberwise_of_maps_to hw (fun p ↦ b p * K (v p) (w p))]
  apply sum_congr rfl
  intro W hW
  have hf : (S.filter (fun p ↦ v p = V)).filter (fun p ↦ w p = W) =
      S.filter (fun p ↦ v p = V ∧ w p = W) := by
    ext p
    simp only [mem_filter]
    tauto
  rw [hf, sum_mul]
  apply sum_congr rfl
  intro p hp
  have h := (mem_filter.mp hp).2
  rw [h.1, h.2]

 theorem typeIFirstNativeB_regroup (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (K : ℕ → ℤ → ℂ) :
    (∑ p ∈ typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β,
      (typeIFirstMellinColumn f d R₀ H₀ ξ p.1.1 p.1.2 *
        star (typeIFirstMellinColumn f d R₀ H₀ ξ p.2.1 p.2.2)) *
      K (typeIFirstNativeModulus d p) (typeIFirstNativeFrequency A p)) =
      ∑ v ∈ (typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β).image
          (typeIFirstNativeModulus d),
        ∑ w ∈ (typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β).image
            (typeIFirstNativeFrequency A),
          typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w * K v w :=
  finite_two_key_fibre_sum _ _ _ _ _

end

end Erdos287.PairPrimeMoment
