import Erdos287.ClassicalDI.TypeI.Gram.Classes
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.WZero.Gamma
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Zero

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment
open scoped SchwartzMap

set_option backward.isDefEq.respectTransparency false

def classZeroSource (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ζ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+) (Vs : Finset ℕ+) : ℝ :=
  ∑ α : ZMod F, ∑ β : ZMod F,
    ‖typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C u Vs {0} (typeISecondCompactPNats C)
      (fun v w => typeIFirstNativeB f d R₀ H₀ ζ R H F α β A v w)‖

theorem classZeroSource_bound_M0 {x D C : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R₀ H₀ ζ : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r ∧ ((d * r : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hH : ∀ h ∈ H, 0 < h) (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (F : ℕ) [NeZero F] (A : ℤ) (hA : A ≠ 0) (u : ℕ+) (Vs : Finset ℕ+) :
    classZeroSource f d R₀ H₀ ζ R H F A D C u Vs ≤
      100 * C * D * x ^ (3 * DITail.omega) * R.card * H.card := by
  classical
  have hz := typeIFirstNativeB_zero_l1_M26 (Threshold.legacy_quarter_le hx) f hf d hd R₀ H₀ ζ
    hR₀ R H hR hH hprod F A hA (Vs.image (fun v : ℕ+ => (v : ℕ)))
  simp_rw [sum_image (fun (v : ℕ+) _ (w : ℕ+) _ he => PNat.coe_injective he)] at hz
  have hs := sum_le_sum (s := (univ : Finset (ZMod F))) (fun α _ =>
    sum_le_sum (s := (univ : Finset (ZMod F))) (fun β _ =>
      typeISecondWZeroSource_bound hD hC u Vs (typeISecondCompactPNats C)
        (fun v w => typeIFirstNativeB f d R₀ H₀ ζ R H F α β A v w)))
  apply hs.trans
  have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 100 * C * D by positivity)
  convert hh using 1 <;> simp only [mul_sum, DITail.omega] <;> ring

theorem classZeroSource_weighted_M0 {x D C : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hscale : ∀ r ∈ R, 0 < r ∧ ((d * r : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hHpos : ∀ h ∈ H, 0 < h) (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (A : ℤ) (hA : A ≠ 0) (ζ : ℝ) (u : ℕ+) (Vs : Finset ℕ+) :
    ((min F H.card : ℕ) : ℝ) / F * classZeroSource f d R₀ H₀ ζ R H F A D C u Vs ≤
      100 * C * D * x ^ (3 * DITail.omega) * R₀ * H₀ ^ 2 / F := by
  have hF0 : (0 : ℝ) < F := by exact_mod_cast NeZero.pos F
  have hr : (R.card : ℝ) ≤ R₀ := by
    exact_mod_cast (card_le_card hR).trans_eq (by simp only [Nat.card_Ico]; omega)
  have hh : (H.card : ℝ) ≤ H₀ := by
    exact_mod_cast (card_le_card hH).trans_eq (by simp only [Nat.card_Ico]; omega)
  have hmin : ((min F H.card : ℕ) : ℝ) ≤ H₀ :=
    (show ((min F H.card : ℕ) : ℝ) ≤ H.card by exact_mod_cast min_le_right F H.card).trans hh
  have hb := classZeroSource_bound_M0 hx hD hC f hf d hd R₀ H₀ ζ (Nat.cast_nonneg _) R H
    (fun r hrR => ⟨(hscale r hrR).1, by exact_mod_cast (mem_Ico.mp (hR hrR)).1, (hscale r hrR).2⟩)
    hHpos hprod F A hA u Vs
  apply (mul_le_mul_of_nonneg_left hb (div_nonneg (Nat.cast_nonneg _) hF0.le)).trans
  have hc : 0 ≤ 100 * C * D * x ^ (3 * DITail.omega) := by
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _)
  have hb' : ((min F H.card : ℕ) : ℝ) * R.card * H.card ≤ (R₀ : ℝ) * H₀ ^ 2 := by
    calc
      _ ≤ (H₀ : ℝ) * R₀ * H₀ := by gcongr
      _ = _ := by ring
  have hx' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hc) hF0.le
  convert hx' using 1 <;> ring

theorem classZeroSource_weighted_rh_M0 {x D C : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (d : ℕ) (hd : 0 < d) (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hscale : ∀ r ∈ R, 0 < r ∧ ((d * r : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (hHpos : ∀ h ∈ H, 0 < h) (hprod : ∀ r ∈ R, ∀ h ∈ H, ((r * h : ℕ) : ℝ) ≤ x ^ (3 : ℕ))
    (A : ℤ) (hA : A ≠ 0) (ζ : ℝ) (u : ℕ+) (Vs : Finset ℕ+) :
    ((min F H.card : ℕ) : ℝ) / F * classZeroSource f d R₀ H₀ ζ R H F A D C u Vs ≤
      100 * C * D * x ^ (3 * DITail.omega) * R₀ * H₀ := by
  have hF0 : (0 : ℝ) < F := by exact_mod_cast NeZero.pos F
  have hw : ((min F H.card : ℕ) : ℝ) / F ≤ 1 :=
    (div_le_one hF0).mpr (by exact_mod_cast min_le_left F H.card)
  have hsource : 0 ≤ classZeroSource f d R₀ H₀ ζ R H F A D C u Vs :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  apply ((mul_le_mul_of_nonneg_right hw hsource).trans_eq (one_mul _)).trans
  have hh := classZeroSource_bound_M0 hx hD hC f hf d hd R₀ H₀ ζ (Nat.cast_nonneg _) R H
    (fun r hrR => ⟨(hscale r hrR).1, by exact_mod_cast (mem_Ico.mp (hR hrR)).1, (hscale r hrR).2⟩)
    hHpos hprod F A hA u Vs
  apply hh.trans
  have hr : (R.card : ℝ) ≤ R₀ := by
    exact_mod_cast (card_le_card hR).trans_eq (by simp only [Nat.card_Ico]; omega)
  have hh' : (H.card : ℝ) ≤ H₀ := by
    exact_mod_cast (card_le_card hH).trans_eq (by simp only [Nat.card_Ico]; omega)
  have hc : 0 ≤ 100 * C * D * x ^ (3 * DITail.omega) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr hc) hh' (Nat.cast_nonneg _) (by positivity)

end

end Erdos287.ClassicalDI.TypeI.Gram
