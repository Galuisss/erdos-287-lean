import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.NatMainDivisor
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.KloostermanCRT

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def primitiveProductFibre (S : Finset (ℕ × ℕ)) (K : ℕ) : Finset (ℕ × ℕ) :=
  S.filter (fun p : ℕ × ℕ ↦ p.1 * p.2 = K)

theorem primitiveProductFibre_card_le (S : Finset (ℕ × ℕ)) (K : ℕ) (hK : K ≠ 0) :
    (primitiveProductFibre S K).card ≤ K.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2, (mem_filter.mp hp).2.symm⟩, hK⟩
  · intro p hp q hq he
    apply Prod.ext he
    have hpos : 0 < p.1 := Nat.pos_of_mul_pos_right
      (show 0 < p.1 * p.2 from (mem_filter.mp hp).2.symm ▸ Nat.pos_of_ne_zero hK)
    have hprod : p.1 * p.2 = q.1 * q.2 := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    rw [← he] at hprod
    exact Nat.eq_of_mul_eq_mul_left hpos hprod

theorem norm_sum_sq_le_card_energy {ι : Type*} (S : Finset ι) (F : ι → ℂ) :
    ‖∑ i ∈ S, F i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖F i‖ ^ 2 := by
  have hn := norm_sum_le S F
  have hc := sum_mul_sq_le_sq_mul_sq (s := S) (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖F i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc

theorem primitiveProductFibre_norm_sq_le (S : Finset (ℕ × ℕ)) (K : ℕ) (hK : K ≠ 0)
    (F : ℕ × ℕ → ℂ) :
    ‖∑ p ∈ primitiveProductFibre S K, F p‖ ^ 2 ≤
      (K.divisors.card : ℝ) * ∑ p ∈ primitiveProductFibre S K, ‖F p‖ ^ 2 :=
  (norm_sum_sq_le_card_energy (primitiveProductFibre S K) F).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast primitiveProductFibre_card_le S K hK)
      (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem primitiveProductFibre_energy_le {α : Type*} [Fintype α]
    (S : Finset (ℕ × ℕ)) (K : ℕ) (hK : K ≠ 0) (F : ℕ × ℕ → α → ℂ) :
    (∑ a : α, ‖∑ p ∈ primitiveProductFibre S K, F p a‖ ^ 2) ≤
      (K.divisors.card : ℝ) * ∑ p ∈ primitiveProductFibre S K, ∑ a : α, ‖F p a‖ ^ 2 := by
  calc
    _ ≤ ∑ a : α, (K.divisors.card : ℝ) * ∑ p ∈ primitiveProductFibre S K, ‖F p a‖ ^ 2 := by
      apply sum_le_sum
      intro a ha
      exact primitiveProductFibre_norm_sq_le S K hK (fun p ↦ F p a)
    _ = _ := by rw [← mul_sum, sum_comm]

theorem combinedFourierFrequency_injective (U V : ℕ) [NeZero U] [NeZero V] (hUV : U.Coprime V) :
    Function.Injective (fun p : ZMod U × ZMod V ↦ combinedFourierFrequency U V p.1 p.2) := by
  intro p q he
  apply Prod.ext
  · have hz := congrArg (fun x : ℤ ↦ (x : ZMod U)) he
    simp only [combinedFourierFrequency, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
      ZMod.natCast_self, neg_zero, zero_mul, sub_zero, ZMod.natCast_zmod_val] at hz
    apply ((ZMod.isUnit_iff_coprime V U).mpr hUV.symm).mul_left_cancel
    simpa only [neg_mul, neg_neg] using congrArg Neg.neg hz
  · have hz := congrArg (fun x : ℤ ↦ (x : ZMod V)) he
    simp only [combinedFourierFrequency, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
      ZMod.natCast_self, neg_zero, zero_mul, zero_sub, ZMod.natCast_zmod_val] at hz
    apply ((ZMod.isUnit_iff_coprime U V).mpr hUV).mul_left_cancel
    simpa only [neg_mul, neg_neg] using congrArg Neg.neg hz

theorem combinedFourierFrequency_nonpos (U V : ℕ) (a : ZMod U) (b : ZMod V) :
    combinedFourierFrequency U V a b ≤ 0 := by
  unfold combinedFourierFrequency
  have h₁ : (0 : ℤ) ≤ (V : ℤ) * a.val := mul_nonneg (Nat.cast_nonneg V) (Nat.cast_nonneg a.val)
  have h₂ : (0 : ℤ) ≤ (U : ℤ) * b.val := mul_nonneg (Nat.cast_nonneg U) (Nat.cast_nonneg b.val)
  linarith

theorem combinedFourierFrequency_eq_zero_iff (U V : ℕ) [NeZero U] [NeZero V]
    (hUV : U.Coprime V) (a : ZMod U) (b : ZMod V) :
    combinedFourierFrequency U V a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hz
    have hp : (a, b) = (0, 0) := combinedFourierFrequency_injective U V hUV
      (by simpa only [combinedFourierFrequency, ZMod.val_zero, Nat.cast_zero, mul_zero, neg_zero, sub_zero] using hz)
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    simp only [combinedFourierFrequency, ZMod.val_zero, Nat.cast_zero, mul_zero, neg_zero, sub_zero]

end

end Erdos287.PairPrimeMoment
