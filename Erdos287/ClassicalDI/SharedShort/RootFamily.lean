import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.IntervalMean.Constants

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {short : ℕ}

theorem actualDensityWeight_root_l1 (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (l : Dispersion.ActualDensityLabel A e N Aux WF short)
    (hl : (l.val.2 : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a : {a // a ∈ retainedAuxiliaryRoots A e l.val.1},
      ‖Dispersion.actualDensityWeight hx f ⟨l, a⟩‖) ≤ N ^ (2 * IntervalMean.v) := by
  have hg := Dispersion.actualDensityLabel_good l
  have hh := Dispersion.retainedRootWFWeight_l1_bound A SieveModel.preCutoff e hx f hf
    l.val.1 l.val.2 hg.1 hg.2.1 hg.2.2.1 (Nat.pos_of_mul_pos_right hg.2.2.2.1) hl
  rw [finset_sum_eq_subtype_sum] at hh
  simpa only [Dispersion.actualDensityWeight, IntervalMean.v, mul_one_div] using hh

theorem actualPairCarrierRootWeight_root_l1 (P : Finset (ℕ × ℕ))
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (l : Dispersion.ActualDensityLabel A e N Aux WF short)
    (hl : (l.val.2 : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a : {a // a ∈ retainedAuxiliaryRoots A e l.val.1},
      ‖actualPairCarrierRootWeight P hx f ⟨l, a⟩‖) ≤ N ^ (2 * IntervalMean.v) :=
  (sum_le_sum fun a _ => actualPairCarrierRootWeight_norm_le P hx f ⟨l, a⟩).trans
    (actualDensityWeight_root_l1 hx f hf l hl)

/-- Literal original root family, with every retained auxiliary root and its original weight. -/
def actualRootFamily (P : Finset (ℕ × ℕ)) (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ℕ → ArithmeticFunction ℂ) (Qset Vset : Finset ℕ) (beta : ℕ → ℂ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) : ℂ :=
  ∑ s ∈ Qset, typeIISharedPairProductNonzeroFamily
    (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
    Dispersion.actualDensityModulus Dispersion.actualDensityResidue
    (actualPairCarrierRootWeight P hx (f s)) Vset beta (mask s) rPhi r hM w L R

theorem actualRootFamily_poisson (P : Finset (ℕ × ℕ))
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ)
    (Qset Vset : Finset ℕ) (beta : ℕ → ℂ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    actualRootFamily P hx f Qset Vset beta mask rPhi r hM w L R =
      ∑ s ∈ Qset, ∑' h : ℤ, if h = 0 then 0 else
        typeIISharedPairProductFrequencyFamily
          (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
          Dispersion.actualDensityModulus Dispersion.actualDensityResidue
          (actualPairCarrierRootWeight P hx (f s)) Vset beta (mask s) rPhi r hM w L R h := by
  unfold actualRootFamily
  apply sum_congr rfl
  intro s hs
  exact typeIIShared_pairProduct_nonzero_family_poisson _ _ _ _ _ _ _ _ _ _ _ _

end
end Erdos287.ClassicalDI.SharedShort
