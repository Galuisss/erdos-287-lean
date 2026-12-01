import Erdos287.RootDistributionReduction.GammaUnitHBBox

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem hb_typeI_outer_selection {σ : ℝ} {block j : ℕ}
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) :
    ∃ i, hbBoxOuterSelection σ block j box = {i} ∧ j ≤ i.val ∧
      σ ≤ boxFactorExponent (FactorableUpper.dyadicUpper block) box i := by
  classical
  refine ⟨Classical.choose hI, ?_, (Classical.choose_spec hI).1,
    (Classical.choose_spec hI).2⟩
  simp only [hbBoxOuterSelection, ite_eq_left hI, hbBoxSelection, dite_eq_left hI]

/-- The original complement of VeryLong bounds the selected dyadic scale. -/
theorem hb_typeI_not_veryLong_scale {N σ : ℝ} {block j : ℕ}
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (hV : ¬hbBoxVeryLong N σ block j box) :
    ∃ i, hbBoxOuterSelection σ block j box = {i} ∧ j ≤ i.val ∧
      σ ≤ boxFactorExponent (FactorableUpper.dyadicUpper block) box i ∧
      (2 : ℝ) ^ box i < N ^ (3 / 5 : ℝ) := by
  obtain ⟨i, hi, hij, hσ⟩ := hb_typeI_outer_selection box hI
  exact ⟨i, hi, hij, hσ, lt_of_not_ge (fun h ↦ hV ⟨i, hi, hij, h⟩)⟩

theorem hb_typeI_not_veryLong_support {N σ : ℝ} {block j u : ℕ}
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (hV : ¬hbBoxVeryLong N σ block j box)
    (hu : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u ≠ 0) :
    (u : ℝ) < 2 * N ^ (3 / 5 : ℝ) := by
  obtain ⟨i, hi, hij, hσ, hscale⟩ := hb_typeI_not_veryLong_scale box hI hV
  rw [hi, hb_singleton_left_factor] at hu
  have hupper : (u : ℝ) < (2 : ℝ) ^ (box i + 1) := by
    exact_mod_cast (dyadicArithmeticFactor_nezero_bounds _ (box i) u hu).2
  rw [pow_succ] at hupper
  nlinarith only [hupper, hscale]

theorem hb_typeI_support_lower {σ : ℝ} {block j u : ℕ}
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box)
    (hu : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u ≠ 0) :
    (FactorableUpper.dyadicUpper block : ℝ) ^ σ ≤ u := by
  obtain ⟨i, hi, hij, hσ⟩ := hb_typeI_outer_selection box hI
  have hx : (1 : ℝ) < FactorableUpper.dyadicUpper block := by
    have hh : 1 ≤ 2 ^ block := Nat.one_le_two_pow
    unfold FactorableUpper.dyadicUpper
    rw [pow_succ]
    exact_mod_cast (show 1 < 2 ^ block * 2 by omega)
  have hs : (∏ a ∈ ({i} : Finset (Fin (HeathBrown.factors (dyadicHBCutoff block) j).length)),
      dyadicArithmeticFactor (HeathBrown.factors (dyadicHBCutoff block) j)[a.val] (box a)) u ≠ 0 := by
    simpa only [hbBoxLeft, hi] using hu
  have hl := (boxedConvolution_support_power hx _ box {i} hs).1
  simp only [sum_singleton] at hl
  exact (Real.rpow_le_rpow_of_exponent_le hx.le hσ).trans hl

theorem hb_typeI_at_one_zero {σ : ℝ} (hσ : 0 < σ) {block j : ℕ}
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) :
    hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0 := by
  by_contra hn
  have hl := hb_typeI_support_lower box hI hn
  have hx : (1 : ℝ) < FactorableUpper.dyadicUpper block := by
    have hh : 1 ≤ 2 ^ block := Nat.one_le_two_pow
    unfold FactorableUpper.dyadicUpper
    rw [pow_succ]
    exact_mod_cast (show 1 < 2 ^ block * 2 by omega)
  have hp := Real.one_lt_rpow hx hσ
  norm_num only [Nat.cast_one] at hl
  linarith only [hp, hl]

end

end Erdos287.PairPrimeMoment
