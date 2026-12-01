import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Large
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Small

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIFirst_dyadic_card_le (S : Finset ℕ) (Y : ℕ) (hS : S ⊆ Ioc Y (2 * Y)) :
    S.card ≤ Y := by
  exact (card_le_card hS).trans_eq (by rw [Nat.card_Ioc]; omega)

theorem typeIFirst_quotient_round_le (Y F : ℕ) (hF : 0 < F) (hFY : F ≤ Y) :
    ((Y / F + 1 : ℕ) : ℝ) ≤ 2 * (Y : ℝ) / F := by
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have hround : 1 ≤ (Y : ℝ) / F := (le_div_iff₀ hFR).mpr (by simpa only [one_mul] using (show (F : ℝ) ≤ Y by exact_mod_cast hFY))
  have hdiv := Nat.cast_div_le (α := ℝ) (m := Y) (n := F)
  push_cast
  rw [mul_div_assoc]
  linarith only [hround, hdiv]

theorem typeIFirst_dyadic_gcd_sum_le (R : Finset ℕ) (R₀ : ℕ) (hR₀ : 0 < R₀)
    (hR : R ⊆ Ioc R₀ (2 * R₀)) (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ r ∈ R, (r.divisors.card : ℝ) ≤ D) :
    (∑ r₁ ∈ R, ∑ r₂ ∈ R, (r₁.gcd r₂ : ℝ) / r₁) ≤ 2 * D * R₀ := by
  have hR₀R : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hh := typeIFirst_sum_gcd_quotient_le R (2 * R₀) R₀ D hR₀R
    (fun r hr ↦ ⟨(lt_of_lt_of_le hR₀ (mem_Ioc.mp (hR hr)).1.le),
      by exact_mod_cast (mem_Ioc.mp (hR hr)).1.le, (mem_Ioc.mp (hR hr)).2⟩) hdiv
  apply hh.trans
  have hc : (R.card : ℝ) ≤ R₀ := by exact_mod_cast typeIFirst_dyadic_card_le R R₀ hR
  calc
    _ = 2 * D * R.card := by push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem typeIFirstFibreEnergy_small_dyadic_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ H₀ : ℕ) (hR : R ⊆ Ioc R₀ (2 * R₀)) (hH : H ⊆ Ioc H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hHF : H₀ < F) (d : ℕ) (hd : 0 < d) (A : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hdiv : ∀ a b p, p ∈ S a b → ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C) :
    (∑ a : ZMod F, ∑ b : ZMod F,
      (typeIFirstFibreEnergy (typeIFirstOffDiagonal (S a b) A) d A : ℝ)) ≤
        2 * C * (R₀ : ℝ) ^ 2 * H₀ / F := by
  have hR' : R ⊆ Ioc R₀ (R₀ + R₀) := by simpa only [two_mul] using hR
  have hH' : H ⊆ Ioc H₀ (H₀ + H₀) := by simpa only [two_mul] using hH
  have hbase := typeIFirstFibreEnergy_small_total_le R H F S hS R₀ R₀ H₀ H₀ hR' hH'
    hHF d hd A C hC hdiv
  apply hbase.trans
  have hcr : (R.card : ℝ) ≤ R₀ := by exact_mod_cast typeIFirst_dyadic_card_le R R₀ hR
  have hch : (H.card : ℝ) ≤ H₀ := by exact_mod_cast typeIFirst_dyadic_card_le H H₀ hH
  have hround := typeIFirst_quotient_round_le R₀ F (NeZero.pos F) hFR
  calc
    _ ≤ C * R₀ * (2 * (R₀ : ℝ) / F) * H₀ := by gcongr
    _ = _ := by ring

theorem typeIFirstFibreEnergy_large_dyadic_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ H₀ : ℕ) (hR : R ⊆ Ioc R₀ (2 * R₀)) (hH : H ⊆ Ioc H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hFH : F ≤ H₀) (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdiv : ∀ a b p, p ∈ S a b → ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C)
    (hdivr : ∀ r ∈ R, (r.divisors.card : ℝ) ≤ D) :
    (∑ a : ZMod F, ∑ b : ZMod F, (typeIFirstFibreEnergy (S a b) d A : ℝ)) ≤
      4 * C * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 +
        4 * C * D * R₀ * (H₀ : ℝ) ^ 3 / F := by
  have hR' : R ⊆ Ioc R₀ (R₀ + R₀) := by simpa only [two_mul] using hR
  have hH' : H ⊆ Ioc H₀ (H₀ + H₀) := by simpa only [two_mul] using hH
  have hbase := typeIFirstFibreEnergy_large_total_le R H F S hS R₀ R₀ H₀ H₀ hR' hH'
    d hd A hA C hC hdiv
  apply hbase.trans
  have hcr : (R.card : ℝ) ≤ R₀ := by exact_mod_cast typeIFirst_dyadic_card_le R R₀ hR
  have hch : (H.card : ℝ) ≤ H₀ := by exact_mod_cast typeIFirst_dyadic_card_le H H₀ hH
  have hroundr := typeIFirst_quotient_round_le R₀ F (NeZero.pos F) hFR
  have hroundh := typeIFirst_quotient_round_le H₀ F (NeZero.pos F) hFH
  have hg := typeIFirst_dyadic_gcd_sum_le R R₀ ((NeZero.pos F).trans_le hFR) hR D hD hdivr
  calc
    _ ≤ C * ((R₀ : ℝ) * (2 * (R₀ : ℝ) / F) * H₀ * (2 * (H₀ : ℝ) / F) +
        (H₀ : ℝ) * H₀ * (2 * (H₀ : ℝ) / F) * (2 * D * R₀)) := by gcongr
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
