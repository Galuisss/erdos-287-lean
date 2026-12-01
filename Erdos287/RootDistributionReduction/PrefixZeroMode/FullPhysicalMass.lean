import Erdos287.RootDistributionReduction.PrefixZeroMode.FullPhysicalFibre
import Erdos287.RootDistributionReduction.PrefixZeroMode.PhysicalLabelMass
import Erdos287.RootDistributionReduction.PrefixZeroMode.ZeroLabelDecay

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem hbRaw_zeroModePhysicalLabelMass_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ)) (H : ℕ) (hHpos : 0 < H)
    (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt (Real.log N)))
    (F S A₁ A₂ R₁ R₂ E J r rPhi : ℕ) (hF : 0 < F)
    {w M : ℝ} (hw : 0 < w) (hM : 0 ≤ M) (L Rwindow : ℝ) :
    zeroModePhysicalLabelMass F S A₁ A₂ R₁ R₂ E J rPhi r ⌊2 * V⌋₊ M w L Rwindow
      (hbRawShortColumn U j a box selection) ≤
      M * (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
        zeroModeDivisorLabelMass F S A₁ A₂ R₂ E J (2 * J + 3) *
          (45 * (V ^ 2 * Real.exp (-Real.sqrt (Real.log N) / 2)) +
            5 * N ^ (4 / (10 : ℝ) ^ 18) *
              (2 * (⌊2 * V⌋₊ : ℝ) ^ 2 / H + ⌊2 * V⌋₊)) := by
  have hN0 := pos_of_M26_quarter_le hN
  apply zeroModePhysicalLabelMass_of_fibres F S A₁ A₂ R₁ R₂ E J (2 * J + 3) rPhi r ⌊2 * V⌋₊
    hF hM w L Rwindow (hbRawShortColumn U j a box selection) (by positivity)
  intro s hs a₁ ha₁ a₂ ha₂ r₂ hr₂
  have hh := hbRaw_physical_class_max_full_fibre_M26 hk U j a box selection e hmax hN
    hVlower hVupper hprod hbox hVN H hHpos hH (F * s * a₁) (F * s * a₂ * r₂) R₁ J r rPhi
    (Nat.mul_pos (Nat.mul_pos hF (mem_Icc.mp hs).1) (mem_Icc.mp ha₁).1)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hF (mem_Icc.mp hs).1) (mem_Icc.mp ha₂).1) (mem_Icc.mp hr₂).1)
    hw hM L Rwindow
  simpa only [Nat.cast_mul] using hh

theorem hbRaw_zeroModePhysicalLabelMass_M26 {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (F S A₁ A₂ R₁ R₂ J r rPhi : ℕ) (hF : 0 < F)
    (hlogF : Real.log F ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) (hJ : J ≤ sieveDimension)
    (hS : (S : ℝ) ≤ N ^ (3 : ℕ)) (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ))
    (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ)) (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ))
    {w M : ℝ} (hw : 0 < w) (hM : 0 ≤ M) (L Rwindow : ℝ) :
    zeroModePhysicalLabelMass F S A₁ A₂ R₁ R₂ (sieveDimension + 2) J rPhi r ⌊2 * V⌋₊ M w L Rwindow
      (hbRawShortColumn U j a box selection) ≤
      M * V ^ 2 / F * (Real.exp (-Real.sqrt (Real.log N) / 4) + N ^ (-(1 / 100 : ℝ))) := by
  have hv : (10 : ℝ) ^ 24 ≤ Real.log N := by
    apply (by norm_num : (10 : ℝ) ^ 24 ≤ (2 : ℝ) ^ (128 : ℕ)).trans
    exact two_pow_le_log_of_M26_quarter_le (by have hh := threshold_exponent_ge_1024; omega) hN
  have hN0 := pos_of_M26_quarter_le hN
  have hVpos : 0 < V := (Real.exp_pos (Real.log N / 15)).trans_le hVlower
  have hV0 : 0 ≤ 2 * V := by linarith only [(Real.exp_pos (Real.log N / 15)).trans_le hVlower]
  let H := ⌊V * Real.exp (-(3 * Real.sqrt (Real.log N)))⌋₊
  have hHpos : 0 < H := (large_ratio_floor_budget hv hVlower
    (show (0 : ℝ) ≤ 0 by rfl) (by linarith only [hV0] : (0 : ℝ) ≤ 2 * V)).1
  have hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt (Real.log N)) := by
    dsimp only [H]
    simpa only [neg_mul] using (Nat.floor_le (by positivity :
      0 ≤ V * Real.exp (-(3 * Real.sqrt (Real.log N)))))
  let C := 45 * (V ^ 2 * Real.exp (-Real.sqrt (Real.log N) / 2)) +
    5 * N ^ (4 / (10 : ℝ) ^ 18) * (2 * (⌊2 * V⌋₊ : ℝ) ^ 2 / H + ⌊2 * V⌋₊)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hfull := hbRaw_zeroModePhysicalLabelMass_bound hk U j a box selection e hmax hN
    hVlower hVupper hprod hbox hVN H hHpos hH F S A₁ A₂ R₁ R₂ (sieveDimension + 2) J r rPhi hF
    hw hM L Rwindow
  have hmass := zeroModeDivisorLabelMass_M26 hN F S A₁ A₂ R₁ R₂ J hF hlogF hJ hS hA₁ hA₂ hR₁ hR₂
  have hsmall := zero_label_small_decay hv
  have hlarge := zero_label_large_decay_M26 hN hVlower (Nat.cast_nonneg ⌊2 * V⌋₊) (Nat.floor_le hV0)
  have hexp : Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) * Real.exp (-Real.sqrt (Real.log N) / 2) =
      Real.exp ((Real.log N) ^ (1 / 1000 : ℝ) - Real.sqrt (Real.log N) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpay : Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) * C ≤
      V ^ 2 * (Real.exp (-Real.sqrt (Real.log N) / 4) + N ^ (-(1 / 100 : ℝ))) := by
    calc
      _ = V ^ 2 * (45 * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ) - Real.sqrt (Real.log N) / 2)) +
          5 * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) * N ^ (4 / (10 : ℝ) ^ 18) *
            (2 * (⌊2 * V⌋₊ : ℝ) ^ 2 / H + ⌊2 * V⌋₊) := by dsimp only [C]; rw [← hexp]; ring
      _ ≤ V ^ 2 * Real.exp (-Real.sqrt (Real.log N) / 4) + V ^ 2 * N ^ (-(1 / 100 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsmall (sq_nonneg V)) hlarge
      _ = _ := by ring
  calc
    _ ≤ M * ((1 + Real.log R₁) ^ (2 ^ (J + 1)) *
        zeroModeDivisorLabelMass F S A₁ A₂ R₂ (sieveDimension + 2) J (2 * J + 3)) * C := by
      simpa only [mul_assoc, C] using hfull
    _ ≤ M * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) / F) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hM) hC
    _ = (M / F) * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) * C) := by ring
    _ ≤ (M / F) * (V ^ 2 * (Real.exp (-Real.sqrt (Real.log N) / 4) + N ^ (-(1 / 100 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hpay (by positivity)
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
