import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.SeriesTail
import Erdos287.RootDistributionReduction.GammaDispersion.SquareBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem typeIIShared_pair_square_nonzero_tail (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (j : ℕ) (hj : 2 ≤ j) {H : ℝ} (hH : 2 ≤ H) :
    ‖(∑' h : ℤ, if h = 0 then 0 else pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        if h = 0 then 0 else pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h‖ ≤
      4 * (Nat.lcm q₁ q₂ : ℝ)⁻¹ *
        (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) *
          ((Nat.lcm q₁ q₂ : ℝ) / H) ^ j * H := by
  let B := ∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖
  let K := (Nat.lcm q₁ q₂ : ℝ)⁻¹ * B * ((Nat.lcm q₁ q₂ : ℝ) / H) ^ j * H ^ 2
  have hL : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)
  have hH0 : 0 < H := by linarith only [hH]
  have hB : 0 ≤ B := integral_nonneg fun x => norm_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hs : Summable (fun h : ℤ =>
      ‖if h = 0 then 0 else pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h‖) := by
    apply ((pairDispersionFrequency_summable (true, true) ψ q₁ q₂ c₁ c₂ m n).update 0 0).norm.congr
    intro h
    by_cases hh : h = 0 <;> simp [hh, Function.update_apply]
  have hb (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖if h.val = 0 then 0 else pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h.val‖ ≤
        K * ((h.val : ℝ) ^ 2)⁻¹ := by
    by_cases h0 : h.val = 0
    · simp only [h0, ite_true, norm_zero]
      exact mul_nonneg hK (inv_nonneg.mpr (sq_nonneg _))
    have ht : H < |(h.val : ℝ)| := by
      have ht' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt hH0.le).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using ht'
    have hf := schwartz_fourier_tail_bound ψ j hj hL hH0 ht
    simp only [h0, ite_false]
    rw [pairSquareFrequency_eq_crt ψ q₁ q₂ c₁ c₂ m n hc₁ hc₂,
      norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (Nat.lcm q₁ q₂ : ℝ)⁻¹ *
          (B * ((Nat.lcm q₁ q₂ : ℝ) / H) ^ j * H ^ 2 * ((h.val : ℝ) ^ 2)⁻¹) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hL.le))
          (pairedCRTPhase_norm_le _ _ _ _ _ _ _) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [K]; ring
  apply (typeIIShared_series_tail_norm _ hs hH hK hb).trans_eq
  dsimp only [K, B]
  generalize ((Nat.lcm q₁ q₂ : ℝ) / H) ^ j = W
  field_simp [hH0.ne']
  <;> ring

end
end Erdos287.PairPrimeMoment
