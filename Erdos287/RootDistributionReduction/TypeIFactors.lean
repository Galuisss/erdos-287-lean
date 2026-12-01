import Erdos287.RootDistributionReduction.HBBoxLengths

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

/-- A selected Type I factor is literally the unit or logarithm factor of the
order-four Heath--Brown identity. -/
theorem hb_nonMoebius_factor (U j : ℕ) (hj : 1 ≤ j) (i : Fin (HeathBrown.factors U j).length)
    (hi : j ≤ i.val) :
    (HeathBrown.factors U j)[i.val] =
      if i.val = j + (j - 1) then ArithmeticFunction.log else (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  have hitop : i.val < 2 * j := by simpa only [HeathBrown.factors_length U hj] using i.isLt
  have hinot : ¬i.val < j := by omega
  by_cases hlast : i.val = j + (j - 1)
  · have hidx : i.val - j - (j - 1) = 0 := by omega
    simp only [HeathBrown.factors, List.getElem_append, List.length_replicate, List.length_append,
      List.length_singleton, hinot, ite_false, hlast, ite_true, List.getElem_replicate]
    simp only [Nat.add_sub_cancel_left, lt_self_iff_false, ite_false, Nat.sub_self, List.getElem_cons_zero]
    simp only [dite_false]
  · have hmid : i.val - j < j - 1 := by omega
    simp only [HeathBrown.factors, List.getElem_append, List.length_replicate, List.length_append,
      List.length_singleton, hinot, ite_false, hlast, hmid, ite_true, List.getElem_replicate]
    have himid : i.val < j + (j - 1) := by omega
    simp only [himid, dite_true, dite_false]

theorem hb_singleton_left_factor (U j : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ) (i : Fin (HeathBrown.factors U j).length) :
    hbBoxLeft U j box {i} = dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] (box i) := by
  simp only [hbBoxLeft, prod_singleton]

theorem hb_typeI_outer_factor {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ σ ≤ boxFactorExponent (FactorableUpper.dyadicUpper block) box i ∧
      hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) =
        dyadicArithmeticFactor
          (if i.val = j + (j - 1) then ArithmeticFunction.log else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (box i) := by
  classical
  refine ⟨Classical.choose hI, (Classical.choose_spec hI).1, (Classical.choose_spec hI).2, ?_⟩
  have hsel : hbBoxOuterSelection σ block j box = {Classical.choose hI} := by
    simp only [hbBoxOuterSelection, ite_eq_left hI, hbBoxSelection, dite_eq_left hI]
  rw [hsel, hb_singleton_left_factor, hb_nonMoebius_factor _ j hj _ (Classical.choose_spec hI).1]

theorem hb_typeI_factor_apply {U j : ℕ} (hj : 1 ≤ j)
    (i : Fin (HeathBrown.factors U j).length) (hi : j ≤ i.val) (b u : ℕ) (hu : 0 < u) :
    dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] b u =
      if u ∈ Ico (2 ^ b) (2 ^ (b + 1)) then
        (if i.val = j + (j - 1) then Real.log u else 1) else 0 := by
  classical
  rw [hb_nonMoebius_factor U j hj i hi]
  by_cases hiLast : i.val = j + (j - 1)
  · rw [ite_eq_left hiLast, ite_eq_left hiLast]
    rfl
  · rw [ite_eq_right hiLast, ite_eq_right hiLast]
    change (if u ∈ Ico (2 ^ b) (2 ^ (b + 1)) then ((ArithmeticFunction.zeta u : ℕ) : ℝ) else 0) = _
    simp only [ArithmeticFunction.zeta_apply, hu.ne', ite_false, Nat.cast_one]

end

end Erdos287.PairPrimeMoment
