import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityData
import Erdos287.RootDistributionReduction.ModerateTypeI.DyadicGeometry
import Erdos287.RootDistributionReduction.TypeIVeryLongWindow
import Erdos287.DITail.Physical

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {short : ℕ}

theorem actualShared_label_root_mass_M26
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hWF : WF ⊆ typeIWFCarrier N) (l : ActualDensityLabel A e N Aux WF short) :
    (∑ a : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1},
      ‖actualDensityWeight hN f ⟨l, a⟩‖) ≤ N ^ (2 * DITail.omega) := by
  have hl := actualDensityLabel_good l
  have hsf : Squarefree l.val.1 := hl.1
  have hcop : l.val.1.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) := hl.2.1
  have hmem : l.val.1 ∈ Aux ∧ l.val.2 ∈ WF := by
    have hp := l.property
    simp only [actualDensityLabels, mem_filter, mem_product] at hp
    exact hp.1
  have haux := retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le hN) (hAux hmem.1)
  have hr := typeIWFCarrier_bounds (pos_of_M26_quarter_le hN) (hWF hmem.2)
  have hrN : (l.val.2 : ℝ) ≤ N ^ (3 : ℕ) := hr.2.trans
    ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
      (by norm_num : (27 / 50 : ℝ) ≤ (3 : ℕ))).trans_eq (Real.rpow_natCast N 3))
  have hmass := actual_retainedRootWFWeight_l1_M26 A (preSieveCutoff sieveDimension) e hN f hf
    l.val.1 l.val.2 hsf hcop haux.2 hr.1 hrN
  change (∑ a : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1},
    ‖retainedRootWFWeight A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f l.val.1 l.val.2 hcop a.val‖) ≤ _
  rw [sum_coe_sort (retainedAuxiliaryRoots A e l.val.1)
    (fun a : ℕ ↦ ‖retainedRootWFWeight A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f l.val.1 l.val.2 hcop a‖)]
  simpa only [DITail.omega, mul_one_div] using hmass

end
end Erdos287.PairPrimeMoment
