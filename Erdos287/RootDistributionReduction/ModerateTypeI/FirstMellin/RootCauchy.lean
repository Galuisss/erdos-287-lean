import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.ClassCauchy
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.OuterClass
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Auxiliary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

 theorem finite_root_class_cauchy {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (κ : ι → ZMod F → ZMod F → ℂ)
    (hκ : ∀ a ∈ S, ∀ α β, ‖κ a α β‖ ≤ 1) (z : ℕ × ℕ → ℂ) :
    ‖∑ a ∈ S, C a * ∑ p ∈ R ×ˢ H, κ a (p.1 : ZMod F) (p.2 : ZMod F) * z p‖ ^ 2 ≤
      (∑ a ∈ S, ‖C a‖) ^ 2 * ((F : ℝ) * (min F H.card : ℕ)) *
        ∑ α : ZMod F, ∑ β : ZMod F, ‖∑ p ∈ typeIFirstRowCarrier R H F α β, z p‖ ^ 2 := by
  classical
  let B := ((F : ℝ) * (min F H.card : ℕ)) *
    ∑ α : ZMod F, ∑ β : ZMod F, ‖∑ p ∈ typeIFirstRowCarrier R H F α β, z p‖ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha (a : ι) (ha : a ∈ S) :
      ‖∑ p ∈ R ×ˢ H, κ a (p.1 : ZMod F) (p.2 : ZMod F) * z p‖ ^ 2 ≤ B := by
    apply (typeIFirstResidueRow_cauchy R H F
      (fun p ↦ κ a (p.1 : ZMod F) (p.2 : ZMod F) * z p)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro α hα
    apply sum_le_sum
    intro β hβ
    have he : typeIFirstResidueRow R H F (fun p ↦ κ a (p.1 : ZMod F) (p.2 : ZMod F) * z p) α β =
        κ a α β * ∑ p ∈ typeIFirstRowCarrier R H F α β, z p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have hh := (mem_filter.mp hp).2
      dsimp only
      rw [hh.1, hh.2]
    rw [he, norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right (hκ a ha α β) (norm_nonneg _)).trans_eq (one_mul _)) 2
  apply (finite_weighted_cauchy S C
    (fun a ↦ ∑ p ∈ R ×ˢ H, κ a (p.1 : ZMod F) (p.2 : ZMod F) * z p)).trans
  calc
    _ ≤ (∑ a ∈ S, ‖C a‖) * ∑ a ∈ S, ‖C a‖ * B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a ha' ↦ mul_le_mul_of_nonneg_left (ha a ha') (norm_nonneg _))
        (sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = _ := by rw [← sum_mul]; dsimp [B]; ring

attribute [local irreducible] sieveDimension M26

 theorem actual_root_class_cauchy_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (κ : ℕ → ZMod F → ZMod F → ℂ)
    (hκ : ∀ a ∈ retainedAuxiliaryRoots A e aux, ∀ α β, ‖κ a α β‖ ≤ 1) (z : ℕ × ℕ → ℂ) :
    let haux := (combinedBV_auxiliary_data A e N hN
      (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).2).2.1
    ‖∑ a ∈ retainedAuxiliaryRoots A e aux,
      (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux a haux : ℂ) *
        ∑ p ∈ R ×ˢ H, κ a (p.1 : ZMod F) (p.2 : ZMod F) * z p‖ ^ 2 ≤
      N ^ (1 / (10 : ℝ) ^ 18) * actualAuxiliaryRootMass A e N hN aux *
        ((F : ℝ) * (min F H.card : ℕ)) *
          ∑ α : ZMod F, ∑ β : ZMod F, ‖∑ p ∈ typeIFirstRowCarrier R H F α β, z p‖ ^ 2 := by
  classical
  intro haux
  have hm : (∑ a ∈ retainedAuxiliaryRoots A e aux,
      ‖(retainedRootCoefficient A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux a haux : ℂ)‖) =
      actualAuxiliaryRootMass A e N hN aux := by
    simp only [actualAuxiliaryRootMass, dif_pos haux, Complex.norm_real, Real.norm_eq_abs]
  have hmass := combinedBV_root_mass_bound A e hN
    (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).2
  have hh := finite_root_class_cauchy (retainedAuxiliaryRoots A e aux)
    (fun a ↦ (retainedRootCoefficient A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux a haux : ℂ)) R H F κ hκ z
  rw [hm] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [pow_two] using mul_le_mul_of_nonneg_right hmass
    (actualAuxiliaryRootMass_nonneg A e N hN aux)

end

end Erdos287.PairPrimeMoment
