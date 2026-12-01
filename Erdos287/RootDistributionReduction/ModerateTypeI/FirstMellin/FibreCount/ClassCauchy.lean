import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.ClassSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstResidueRow (R H : Finset ℕ) (F : ℕ) [NeZero F] (z : ℕ × ℕ → ℂ)
    (a b : ZMod F) : ℂ := ∑ p ∈ typeIFirstRowCarrier R H F a b, z p

theorem typeIFirstResidueRow_sum (R H : Finset ℕ) (F : ℕ) [NeZero F] (z : ℕ × ℕ → ℂ) :
    (∑ a : ZMod F, ∑ b : ZMod F, typeIFirstResidueRow R H F z a b) =
      ∑ p ∈ R ×ˢ H, z p := by
  classical
  have he (a b : ZMod F) : typeIFirstRowCarrier R H F a b =
      (((R ×ˢ H).filter (fun p ↦ (p.1 : ZMod F) = a)).filter
        (fun p ↦ (p.2 : ZMod F) = b)) := by
    ext p
    simp [typeIFirstRowCarrier, and_assoc]
  unfold typeIFirstResidueRow
  simp_rw [he]
  rw [show (∑ a : ZMod F, ∑ b : ZMod F,
      ∑ p ∈ ((R ×ˢ H).filter (fun p ↦ (p.1 : ZMod F) = a)).filter
        (fun p ↦ (p.2 : ZMod F) = b), z p) =
      ∑ a : ZMod F, ∑ p ∈ (R ×ˢ H).filter (fun p ↦ (p.1 : ZMod F) = a), z p from by
    apply sum_congr rfl
    intro a ha
    exact sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ (p.2 : ZMod F))
      (fun p hp ↦ mem_univ _) z]
  exact sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ (p.1 : ZMod F))
    (fun p hp ↦ mem_univ _) z

/-- The first residue-class Cauchy factor uses exactly the nonempty original columns. -/
theorem typeIFirstResidueRow_cauchy (R H : Finset ℕ) (F : ℕ) [NeZero F] (z : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ R ×ˢ H, z p‖ ^ 2 ≤ (F : ℝ) * (min F H.card : ℕ) *
      ∑ a : ZMod F, ∑ b : ZMod F, ‖typeIFirstResidueRow R H F z a b‖ ^ 2 := by
  classical
  let J := typeIFirstRowClassSupport R H F
  let G : ZMod F × ZMod F → ℂ := fun p ↦ typeIFirstResidueRow R H F z p.1 p.2
  have hz (p : ZMod F × ZMod F) (hp : p ∉ J) : G p = 0 := by
    have he : typeIFirstRowCarrier R H F p.1 p.2 = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro hn
      exact hp ((mem_typeIFirstRowClassSupport R H F p.1 p.2).mpr hn)
    simp only [G, typeIFirstResidueRow, he, sum_empty]
  have hsum : (∑ p ∈ J, G p) = ∑ p ∈ R ×ˢ H, z p := by
    calc
      _ = ∑ p : ZMod F × ZMod F, G p := sum_subset (subset_univ J) (fun p hp hpn ↦ hz p hpn)
      _ = ∑ a : ZMod F, ∑ b : ZMod F, typeIFirstResidueRow R H F z a b := by
        rw [Fintype.sum_prod_type]
      _ = _ := typeIFirstResidueRow_sum R H F z
  have hcs := finite_weighted_cauchy J (fun _ ↦ (1 : ℂ)) G
  simp only [one_mul, norm_one, sum_const, nsmul_eq_mul, mul_one, hsum] at hcs
  apply hcs.trans
  apply mul_le_mul
  · exact_mod_cast typeIFirstRowClassSupport_card_le R H F
  · calc
      _ ≤ ∑ p : ZMod F × ZMod F, ‖G p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ ↦ sq_nonneg _)
      _ = _ := by rw [Fintype.sum_prod_type]
  · exact sum_nonneg fun _ _ ↦ sq_nonneg _
  · positivity

theorem typeIFirstResidueRow_cauchy_Ico (R H : Finset ℕ) (F H₀ : ℕ) [NeZero F]
    (hH : H ⊆ Ico H₀ (2 * H₀)) (z : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ R ×ˢ H, z p‖ ^ 2 ≤ (F : ℝ) * H₀ *
      ∑ a : ZMod F, ∑ b : ZMod F, ‖typeIFirstResidueRow R H F z a b‖ ^ 2 := by
  apply (typeIFirstResidueRow_cauchy R H F z).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast (min_le_right F H.card).trans (typeIFirst_Ico_card_le H H₀ hH)

end

end Erdos287.PairPrimeMoment
