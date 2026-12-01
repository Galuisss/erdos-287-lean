import Erdos287.RootDistributionReduction.GammaDispersion.MixedSeparated

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap

attribute [local instance] lcmNeZero

theorem periodicSchwartzNonzero_modulus_congr (ψ : 𝓢(ℝ, ℂ))
    (q Q : ℕ) [NeZero q] [NeZero Q] (h : q = Q) (F : ℕ → ℂ) :
    periodicSchwartzNonzero ψ q (fun z ↦ F z.val) =
      periodicSchwartzNonzero ψ Q (fun z ↦ F z.val) := by
  subst Q
  rfl

theorem periodicSchwartzNonzero_star (ψ : 𝓢(ℝ, ℂ)) (Y q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) (hreal : ∀ x, star (ψ x) = ψ x)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    periodicSchwartzNonzero ψ q (fun z ↦ star (F z)) = star (periodicSchwartzNonzero ψ q F) := by
  have hI : star (∫ x : ℝ, ψ x) = ∫ x : ℝ, ψ x := by
    rw [Complex.star_def, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with x
    exact hreal x
  rw [periodicSchwartzNonzero_eq_count_sub_average ψ Y q _ hψ,
    periodicSchwartzNonzero_eq_count_sub_average ψ Y q F hψ]
  simp only [star_sub, star_mul, star_sum, star_inv₀, star_natCast, hI, hreal,
    mul_comm, mul_left_comm, mul_assoc]

theorem pairMixedNonzero_swap (ψ : 𝓢(ℝ, ℂ))
    (Y q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hreal : ∀ x, star (ψ x) = ψ x)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑' h : ℤ, if h = 0 then 0 else pairDispersionFrequency (false, true) ψ q₁ q₂ c₁ c₂ m n h) =
      star (∑' h : ℤ, if h = 0 then 0 else pairDispersionFrequency (true, false) ψ q₂ q₁ c₂ c₁ n m h) := by
  unfold pairDispersionFrequency pairDispersionResidue
  simp only [Bool.false_eq_true, ite_true, ite_false]
  change periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂)
    (fun z ↦ productResidueMean q₁ m z.val * star (productResidueCount q₂ c₂ n z.val)) =
      star (periodicSchwartzNonzero ψ (Nat.lcm q₂ q₁)
        (fun z ↦ productResidueCount q₂ c₂ n z.val * star (productResidueMean q₁ m z.val)))
  rw [periodicSchwartzNonzero_modulus_congr ψ (Nat.lcm q₂ q₁) (Nat.lcm q₁ q₂)
    (Nat.lcm_comm q₂ q₁) (fun u ↦ productResidueCount q₂ c₂ n u * star (productResidueMean q₁ m u))]
  rw [← periodicSchwartzNonzero_star ψ Y _ _ hreal hψ]
  congr 1
  funext z
  rw [star_mul, star_star]

theorem pairMixedNonzero_reverse_separated (ψ : 𝓢(ℝ, ℂ))
    (Y q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc : c₂.Coprime q₂) {M B J D Q : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hD : 0 < D)
    (hqQ : (q₂ : ℝ) ≤ Q) (hreal : ∀ x, star (ψ x) = ψ x)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0)
    (hbound : ∀ u ∈ Icc 0 Y, ‖ψ u‖ ≤ 1)
    (hI : (∫ x : ℝ, ‖ψ x‖) ≤ J)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B) :
    ‖∑' h : ℤ, if h = 0 then 0 else
      pairDispersionFrequency (false, true) ψ q₁ q₂ c₁ c₂ m n h‖ ≤
      (4 * B * Q ^ 2 * D / M + ((Y : ℝ) + J) / D + 2 * Q) *
        totientDivisorSquare q₁ * totientDivisorSquare q₂ := by
  rw [pairMixedNonzero_swap ψ Y q₁ q₂ c₁ c₂ m n hreal hψ, norm_star]
  apply (pairMixedNonzero_separated ψ Y q₂ q₁ c₂ c₁ n m hc hM hB hJ hD hqQ hψ hbound hI htwo).trans_eq
  ring

end

end Erdos287.PairPrimeMoment
