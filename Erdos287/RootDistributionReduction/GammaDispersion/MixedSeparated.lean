import Erdos287.RootDistributionReduction.GammaDispersion.MixedBound
import Erdos287.RootDistributionReduction.GammaDispersion.MeanGlobal

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap

theorem divisor_card_div_totient_le_square (q : ℕ) [NeZero q] :
    (q.divisors.card : ℝ) / q.totient ≤ totientDivisorSquare q := by
  have hc : 1 ≤ q.divisors.card := one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne q)⟩
  have hcR : (1 : ℝ) ≤ q.divisors.card := by exact_mod_cast hc
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [hcR]

theorem reciprocal_le_totientDivisorSquare (q : ℕ) [NeZero q] :
    (q : ℝ)⁻¹ ≤ totientDivisorSquare q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc : (1 : ℝ) ≤ q.divisors.card := by
    exact_mod_cast (one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne q)⟩ : 1 ≤ q.divisors.card)
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  rw [← one_div]
  unfold totientDivisorSquare
  apply (div_le_div_iff₀ hq hφ).mpr
  nlinarith only [hφq, mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 by nlinarith only [hc]) hq.le]

theorem bounded_modulus_totientDivisorSquare (q : ℕ) [NeZero q] {Q : ℝ} (hqQ : (q : ℝ) ≤ Q) :
    (q : ℝ) ≤ Q ^ 2 * totientDivisorSquare q ∧ 1 ≤ Q * totientDivisorSquare q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hD : 0 ≤ totientDivisorSquare q := by unfold totientDivisorSquare; positivity
  have hbase : 1 ≤ (q : ℝ) * totientDivisorSquare q := by
    have hh := mul_le_mul_of_nonneg_left (reciprocal_le_totientDivisorSquare q) hq.le
    simpa only [mul_inv_cancel₀ hq.ne'] using hh
  have hsecond := hbase.trans (mul_le_mul_of_nonneg_right hqQ hD)
  refine ⟨?_, hsecond⟩
  calc
    _ ≤ Q := hqQ
    _ ≤ Q * (Q * totientDivisorSquare q) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsecond (hq.le.trans hqQ)
    _ = _ := by ring

theorem pairMixedNonzero_separated (ψ : 𝓢(ℝ, ℂ))
    (Y q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc : c₁.Coprime q₁) {M B J D Q : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hD : 0 < D)
    (hqQ : (q₁ : ℝ) ≤ Q)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0)
    (hbound : ∀ u ∈ Icc 0 Y, ‖ψ u‖ ≤ 1)
    (hI : (∫ x : ℝ, ‖ψ x‖) ≤ J)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B) :
    ‖∑' h : ℤ, if h = 0 then 0 else
      pairDispersionFrequency (true, false) ψ q₁ q₂ c₁ c₂ m n h‖ ≤
      (4 * B * Q ^ 2 * D / M + ((Y : ℝ) + J) / D + 2 * Q) *
        totientDivisorSquare q₁ * totientDivisorSquare q₂ := by
  have hq₁ : (0 : ℝ) < q₁ := by exact_mod_cast NeZero.pos q₁
  have hQ : 0 < Q := hq₁.trans_le hqQ
  have hD₁ : 0 ≤ totientDivisorSquare q₁ := by unfold totientDivisorSquare; positivity
  have hD₂ : 0 ≤ totientDivisorSquare q₂ := by unfold totientDivisorSquare; positivity
  have hscale := bounded_modulus_totientDivisorSquare q₁ hqQ
  have hsmall : 4 * B * q₁ * D / M ≤ (4 * B * Q ^ 2 * D / M) * totientDivisorSquare q₁ := by
    have hh := mul_le_mul_of_nonneg_left hscale.1 (show 0 ≤ 4 * B * D / M by positivity)
    convert hh using 1 <;> ring
  have hlarge : ((Y : ℝ) + J) / ((q₁ : ℝ) * D) ≤ (((Y : ℝ) + J) / D) * totientDivisorSquare q₁ := by
    have hh := mul_le_mul_of_nonneg_left (reciprocal_le_totientDivisorSquare q₁)
      (show 0 ≤ ((Y : ℝ) + J) / D by positivity)
    convert hh using 1 <;> ring
  have hcount : (2 : ℝ) ≤ 2 * Q * totientDivisorSquare q₁ := by
    have hh := mul_le_mul_of_nonneg_left hscale.2 (show (0 : ℝ) ≤ 2 by norm_num)
    convert hh using 1 <;> ring
  have hsum := add_le_add (add_le_add hsmall hlarge) hcount
  have hsum' : 4 * B * q₁ * D / M + ((Y : ℝ) + J) / ((q₁ : ℝ) * D) + 2 ≤
      (4 * B * Q ^ 2 * D / M + ((Y : ℝ) + J) / D + 2 * Q) * totientDivisorSquare q₁ := by
    convert hsum using 1 <;> ring
  apply (pairMixedNonzero_bound ψ Y q₁ q₂ c₁ c₂ m n hc hM hB hJ hD hψ hbound hI htwo).trans
  apply (mul_le_mul (divisor_card_div_totient_le_square q₂) hsum'
    (by positivity) hD₂).trans_eq
  ring

end

end Erdos287.PairPrimeMoment
