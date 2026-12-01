import Erdos287.ClassicalDI.SharedShort.UnitZero.LabelBudget
import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.LargePayment

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem typeIISharedLargeZeroLabelMass_M0 {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V) (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (F S Smax A₁ A₂ R₁ R₂ J r rPhi : ℕ) (hF : 0 < F) (hS : 0 < S)
    (C : Finset ℕ) (hC : C ⊆ Icc 1 Smax)
    (hSV : (S : ℝ) ≤ V * N ^ (-(1 / 20000000000 : ℝ)))
    (hlogF : Real.log F ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) (hJ : J ≤ sieveDimension)
    (hSmax : (Smax : ℝ) ≤ N ^ (3 : ℕ))
    (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ)) (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ)) (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ))
    {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ) :
    typeIISharedLargeZeroLabelMass F A₁ A₂ R₁ R₂ (sieveDimension + 2) J
      ⌊V * Real.exp (-(3 * Real.sqrt (Real.log N)))⌋₊ rPhi r ⌊2 * V⌋₊ C M w L R
        (hbRawShortColumn U j a box selection) ≤
      M * V ^ 2 / ((F : ℝ) * S) * N ^ (-(1 / 40000000000 : ℝ)) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hv := Deletion.Generic.log_ge_one_e24_of_quarter hN
  have hv' : (10 : ℝ) ^ 24 ≤ Real.log N := by norm_num at hv ⊢; exact hv
  have hV0 := (Real.exp_pos _).trans_le hVlower
  let H := ⌊V * Real.exp (-(3 * Real.sqrt (Real.log N)))⌋₊
  have hH : 0 < H := (large_ratio_floor_budget hv' hVlower
    (show (0 : ℝ) ≤ 0 by rfl) (by linarith only [hV0] : (0 : ℝ) ≤ 2 * V)).1
  let Elarge := 5 * N ^ (4 / (10 : ℝ) ^ 18) * (2 * (⌊2 * V⌋₊ : ℝ) ^ 2 / H + ⌊2 * V⌋₊)
  have hElarge : 0 ≤ Elarge := by dsimp only [Elarge]; positivity
  have hβ (n : ℕ) (hn : n ∈ Icc 1 ⌊2 * V⌋₊) :
      ‖hbRawShortColumn U j a box selection n‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) :=
    hbRawShortColumn_uniform_M26 hk U j a box selection e hmax (Threshold.legacy_quarter_le hN) hVupper hprod n
      (mem_Icc.mp hn).1 ((by exact_mod_cast (mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊2 * V⌋₊).trans
        ((Nat.floor_le (by positivity : 0 ≤ 2 * V)).trans hVN))
  have hfull := typeIISharedLargeZeroLabelMass_bound F Smax A₁ A₂ R₁ R₂ (sieveDimension + 2)
    J H rPhi r ⌊2 * V⌋₊ hF hH C hC hM
    (by positivity : 0 ≤ N ^ (2 / (10 : ℝ) ^ 18)) w L R _ hβ
  rw [← Real.rpow_add hN0,
    show (2 : ℝ) / 10 ^ 18 + 2 / 10 ^ 18 = 4 / 10 ^ 18 by ring] at hfull
  have hmass := zeroModeDivisorLabelMass_M0 hN F Smax A₁ A₂ R₁ R₂ J hF hlogF hJ
    hSmax hA₁ hA₂ hR₁ hR₂
  have hpow (t : ℝ) : N ^ t = Real.exp (t * Real.log N) := by
    rw [Real.rpow_def_of_pos hN0, mul_comm]
  have hpay := typeIIShared_large_zero_floor_budget hv' hVlower
    (Nat.cast_nonneg ⌊2 * V⌋₊) (Nat.floor_le (by positivity : 0 ≤ 2 * V))
    (Nat.cast_nonneg S) (by simpa only [hpow] using hSV)
  have hpay' : Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) * Elarge ≤
      (V ^ 2 * N ^ (-(1 / 40000000000 : ℝ))) / S := by
    apply (le_div_iff₀ (by exact_mod_cast hS : (0 : ℝ) < S)).mpr
    dsimp only [Elarge, H]
    rw [hpow, hpow]
    convert hpay using 1 <;> ring
  calc
    _ ≤ M * ((1 + Real.log R₁) ^ (2 ^ (J + 1)) *
        zeroModeDivisorLabelMass F Smax A₁ A₂ R₂ (sieveDimension + 2) J (2 * J + 3)) * Elarge := by
      simpa only [mul_assoc, Elarge] using hfull
    _ ≤ M * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) / F) * Elarge :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hM) hElarge
    _ = (M / F) * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) * Elarge) := by ring
    _ ≤ (M / F) * ((V ^ 2 * N ^ (-(1 / 40000000000 : ℝ))) / S) :=
      mul_le_mul_of_nonneg_left hpay' (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
