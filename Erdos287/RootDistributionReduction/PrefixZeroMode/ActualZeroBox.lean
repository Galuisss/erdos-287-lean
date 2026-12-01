import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroEnvelope
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroLabelBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

def zeroModeLabelPairKernel (base E J rPhi r Mshort : ℕ) (M w L R : ℝ)
    (β : ℕ → ℂ) (p q : ℕ × ℕ) : ℝ :=
  ((p.1.divisors.card : ℝ) ^ E * (p.2.divisors.card : ℝ) ^ J) *
    ((q.1.divisors.card : ℝ) ^ E * (q.2.divisors.card : ℝ) ^ J) *
      ((M / (Nat.lcm (base * p.1 * p.2) (base * q.1 * q.2) : ℝ)) *
        physicalProductRatioClassMax rPhi r Mshort w L R w L R M β β
          (base * p.1 * p.2) (base * q.1 * q.2))

theorem zeroModeLabelPairKernel_nonneg (base E J rPhi r Mshort : ℕ)
    (hbase : 0 < base) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (β : ℕ → ℂ) (p q : ℕ × ℕ) (hq₁ : 0 < q.1) (hq₂ : 0 < q.2) :
    0 ≤ zeroModeLabelPairKernel base E J rPhi r Mshort M w L R β p q := by
  apply mul_nonneg (by positivity)
  exact mul_nonneg (div_nonneg hM (Nat.cast_nonneg _))
    (physicalProductRatioClassMax_nonneg rPhi r Mshort w L R w L R M β β _ _
      (Nat.mul_pos (Nat.mul_pos hbase hq₁) hq₂))

theorem nonnegative_pair_sum_subset {α : Type*} [DecidableEq α]
    (S T : Finset α) (hST : S ⊆ T) (K : α → α → ℝ)
    (hK : ∀ p ∈ T, ∀ q ∈ T, 0 ≤ K p q) :
    (∑ p ∈ S, ∑ q ∈ S, K p q) ≤ ∑ p ∈ T, ∑ q ∈ T, K p q := by
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ T, K p q :=
      sum_le_sum fun p hp ↦ sum_le_sum_of_subset_of_nonneg hST
        (fun q hq _ ↦ hK p (hST hp) q hq)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST
      (fun p hp _ ↦ sum_nonneg fun q hq ↦ hK p hp q hq)

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualDensityLabels_subset_box (Amax Rmax : ℕ)
    (hS : ∀ a ∈ S, a ≤ Amax) (hT : ∀ t ∈ T, t ≤ Rmax) :
    actualDensityLabels A e N S T short ⊆ (Icc 1 Amax) ×ˢ (Icc 1 Rmax) := by
  intro p hp
  have hm := mem_filter.mp hp
  have hmem := mem_product.mp hm.1
  have hgood := hm.2
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hgood.1.ne_zero, hS p.1 hmem.1⟩,
    mem_Icc.mpr ⟨(Nat.pos_of_mul_pos_right hgood.2.2.2.1), hT p.2 hmem.2⟩⟩

theorem actualDensityLabelModulus_eq_fixed (d : ActualDensityLabel A e N S T short) :
    actualDensityLabelModulus d =
      (zeroModeFixedModulus A (e (.inl 0)) * short) * d.val.1 * d.val.2 := by
  dsimp only [actualDensityLabelModulus, zeroModeFixedModulus]
  ring

theorem actualZeroLabelEnvelope_le_box (Amax Rmax : ℕ)
    (hS : ∀ a ∈ S, a ≤ Amax) (hT : ∀ t ∈ T, t ≤ Rmax) (hshort : 0 < short)
    (rPhi r Mshort J : ℕ) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    actualZeroLabelEnvelope (A := A) (e := e) (N := N) (S := S) (T := T) (short := short)
      rPhi r Mshort J M w L R U j a box selection ≤
      ∑ a₁ ∈ Icc 1 Amax, ∑ a₂ ∈ Icc 1 Amax, ∑ r₂ ∈ Icc 1 Rmax, ∑ r₁ ∈ Icc 1 Rmax,
        zeroModeLabelPairKernel (zeroModeFixedModulus A (e (.inl 0)) * short)
          (sieveDimension + 2) J rPhi r Mshort M w L R (hbRawShortColumn U j a box selection)
          (a₁, r₁) (a₂, r₂) := by
  let K := zeroModeLabelPairKernel (zeroModeFixedModulus A (e (.inl 0)) * short)
    (sieveDimension + 2) J rPhi r Mshort M w L R (hbRawShortColumn U j a box selection)
  have he : actualZeroLabelEnvelope (A := A) (e := e) (N := N) (S := S) (T := T) (short := short)
      rPhi r Mshort J M w L R U j a box selection =
      ∑ p ∈ actualDensityLabels A e N S T short, ∑ q ∈ actualDensityLabels A e N S T short, K p q := by
    rw [finset_pair_sum_eq_subtype_sum]
    unfold actualZeroLabelEnvelope
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    simp only [K, zeroModeLabelPairKernel, actualDensityLabelModulus_eq_fixed]
  rw [he]
  have hh := nonnegative_pair_sum_subset _ _
    (actualDensityLabels_subset_box (A := A) (e := e) (N := N) (short := short) Amax Rmax hS hT) K
    (fun p hp q hq ↦ zeroModeLabelPairKernel_nonneg _ _ _ _ _ _
      (Nat.mul_pos (zeroModeFixedModulus_pos A _) hshort) hM w L R _ p q
      (mem_Icc.mp (mem_product.mp hq).1).1 (mem_Icc.mp (mem_product.mp hq).2).1)
  apply hh.trans_eq
  simp only [sum_product]
  apply sum_congr rfl
  intro a₁ ha₁
  rw [sum_comm]
  apply sum_congr rfl
  intro a₂ ha₂
  rw [sum_comm]

end

end Erdos287.PairPrimeMoment
