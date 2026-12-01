import Erdos287.ClassicalDI.SharedShort.UnitZero.LabelBudget
import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.SmallPayment

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem typeIISharedSmallZeroLabelMass_M0 {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt (Real.log N)))
    (F S A₁ A₂ R₁ R₂ J r rPhi : ℕ) (hF : 0 < F) (hS : 0 < S)
    (C : Finset ℕ) (hCS : ∀ s ∈ C, S ≤ s)
    (hlogF : Real.log F ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) (hJ : J ≤ sieveDimension)
    (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ)) (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ)) (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ))
    {w M : ℝ} (hw : 0 < w) (hM : 0 ≤ M) (L R : ℝ) :
    typeIISharedSmallZeroLabelMass F A₁ A₂ R₁ R₂ (sieveDimension + 2) J H rPhi r
      ⌊2 * V⌋₊ C M w L R (hbRawShortColumn U j a box selection) ≤
      M * V ^ 2 / ((F : ℝ) * S) * Real.exp (-Real.sqrt (Real.log N) / 8) := by
  have hv := Deletion.Generic.log_ge_one_e24_of_quarter hN
  have hV0 := (Real.exp_pos _).trans_le hVlower
  have hHcap : (H : ℝ) ≤ N ^ (3 : ℕ) := by
    apply hH.trans
    apply le_trans _ hVN
    have he : Real.exp (-3 * Real.sqrt (Real.log N)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [Real.sqrt_nonneg (Real.log N)])
    nlinarith only [mul_le_mul_of_nonneg_left he hV0.le, hV0]
  have hsmall := typeIISharedSmallZeroLabelMass_bound hk U j a box selection e hmax hv
    hVlower hVupper hprod hbox H hH F S A₁ A₂ R₁ R₂ (sieveDimension + 2) J r rPhi hF hS
    C hCS hw hM L R
  have hmass := typeIISharedZeroLabelMass_M0 hN F A₁ A₂ R₁ R₂ J hF hlogF hJ
    hA₁ hA₂ hR₁ hR₂
  have hpay := typeIIShared_small_zero_polylog_M26 (Threshold.legacy_quarter_le hN) H hHcap
  calc
    _ ≤ ((60 * M * V ^ 2 / S) * (2 + Real.log N) ^ (65552 : ℕ) *
        (1 + Real.log H) ^ (2 : ℕ) * Real.exp (-Real.sqrt (Real.log N) / 4)) *
          (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) / F) :=
      hsmall.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = (M * V ^ 2 / ((F : ℝ) * S)) *
        (60 * (2 + Real.log N) ^ (65552 : ℕ) * (1 + Real.log H) ^ (2 : ℕ) *
          Real.exp ((Real.log N) ^ (1 / 1000 : ℝ) - Real.sqrt (Real.log N) / 4)) := by
      rw [Real.exp_sub, neg_div, Real.exp_neg]
      generalize (2 + Real.log N) ^ (65552 : ℕ) = X
      generalize (1 + Real.log H) ^ (2 : ℕ) = Y
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpay (by positivity)

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
