import Erdos287.RootDistributionReduction.GammaDispersion.SquarePhase
import Erdos287.RootDistributionReduction.GammaDispersion.PeriodLift

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem pairedCRTPhase_norm_le (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) :
    ‖pairedCRTPhase q₁ q₂ c₁ c₂ m n h‖ ≤ 1 := by
  unfold pairedCRTPhase
  split_ifs <;> simp only [Kloosterman.stdAddChar_norm, norm_zero] <;> norm_num

theorem pairSquareFrequency_zero_norm (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) :
    ‖pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n 0‖ ≤
      (Nat.lcm q₁ q₂ : ℝ)⁻¹ * (∫ x : ℝ, ‖ψ x‖) := by
  rw [pairSquareFrequency_eq_crt ψ q₁ q₂ c₁ c₂ m n hc₁ hc₂,
    Int.cast_zero, zero_div, Poisson.fourier_zero, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (pairedCRTPhase_norm_le q₁ q₂ c₁ c₂ m n 0) (by positivity)).trans
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

theorem productResidueCount_cast_val (q Q c m u : ℕ) [NeZero q] [NeZero Q] (hqQ : q ∣ Q) :
    productResidueCount q c m (u : ZMod Q).val = productResidueCount q c m u := by
  have hh : ((u : ZMod Q).val : ZMod q) = (u : ZMod q) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mpr
    change (u : ZMod Q).val % q = u % q
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd u hqQ]
  simp only [productResidueCount, hh]

theorem pairSquareNonzero_count_sub_zero (ψ : 𝓢(ℝ, ℂ))
    (Y q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂) (pairDispersionResidue (true, true) q₁ q₂ c₁ c₂ m n) =
      (∑ u ∈ Icc 0 Y, ψ u * (productResidueCount q₁ c₁ m u * star (productResidueCount q₂ c₂ n u))) -
        pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n 0 := by
  rw [periodicSchwartzNonzero_eq_count_sub_average ψ Y _ _ hψ]
  rw [pairDispersionFrequency, periodicSchwartzFrequency_zero]
  congr 1
  apply sum_congr rfl
  intro u hu
  simp only [pairDispersionResidue, ite_true,
    productResidueCount_cast_val q₁ (Nat.lcm q₁ q₂) c₁ m u (Nat.dvd_lcm_left _ _),
    productResidueCount_cast_val q₂ (Nat.lcm q₁ q₂) c₂ n u (Nat.dvd_lcm_right _ _)]

end

end Erdos287.PairPrimeMoment
