import Erdos287.RootDistributionReduction.FiniteConvolution
import Erdos287.RootDistributionReduction.HBBoxSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

/-- The exact HB block is a finite sum of genuinely separated convolution
coefficients. The full product interval remains in `productPairDomain`. -/
theorem dyadicFactorBlock_eq_separated_boxes (s : Finset ℕ) (w : ℕ → ℂ) (b j : ℕ) (hj : 1 ≤ j)
    (selection : (box : Fin (HeathBrown.factors (dyadicHBCutoff b) j).length → ℕ) →
      Finset (Fin (HeathBrown.factors (dyadicHBCutoff b) j).length)) :
    dyadicFactorBlock s w b j =
      ∑ box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff b) j).length (s.sup id),
        ∑ p ∈ productPairDomain (dyadicSlice s b),
          (hbBoxLeft (dyadicHBCutoff b) j box (selection box) p.1 : ℂ) *
            (hbBoxRight (dyadicHBCutoff b) j box (selection box) p.2 : ℂ) * w (p.1 * p.2) := by
  classical
  rw [← weightedFactorSum_dyadic]
  unfold HeathBrown.weightedFactorSum
  calc
    _ = ∑ m ∈ dyadicSlice s b,
        ((∑ box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff b) j).length (s.sup id),
          (hbBoxLeft (dyadicHBCutoff b) j box (selection box) *
            hbBoxRight (dyadicHBCutoff b) j box (selection box)) m : ℝ) : ℂ) * w m := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmB : m ≤ s.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hm).1
      rw [hbFactorSum_eq_separated_boxes _ j hj hmB selection]
    _ = ∑ box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff b) j).length (s.sup id),
        ∑ m ∈ dyadicSlice s b,
          ((hbBoxLeft (dyadicHBCutoff b) j box (selection box) *
            hbBoxRight (dyadicHBCutoff b) j box (selection box)) m : ℂ) * w m := by
      simp_rw [complex_finset_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro box hbox
      exact convolution_weighted_sum_eq_pairs _ _ _ _

theorem dyadic_selected_product_support {ι : Type*} (S : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (box : ι → ℕ) {m : ℕ}
    (hm : (∏ i ∈ S, dyadicArithmeticFactor (f i) (box i)) m ≠ 0) :
    (∏ i ∈ S, 2 ^ box i) ≤ m ∧ m ≤ (∏ i ∈ S, 2 ^ box i) * 2 ^ S.card := by
  have hbound := arithmetic_prod_support_bounds S
    (fun i ↦ dyadicArithmeticFactor (f i) (box i)) (fun i ↦ 2 ^ box i) (fun i ↦ 2 ^ (box i + 1))
    (fun i hi n hn ↦ by
      have hmem : n ∈ Finset.Ico (2 ^ box i) (2 ^ (box i + 1)) := by
        by_contra hnot
        exact hn (ite_eq_right hnot)
      exact ⟨(Finset.mem_Ico.mp hmem).1, (Finset.mem_Ico.mp hmem).2.le⟩) m hm
  refine ⟨hbound.1, hbound.2.trans_eq ?_⟩
  simp only [pow_succ, Finset.prod_mul_distrib, Finset.prod_const]

end

end Erdos287.PairPrimeMoment
