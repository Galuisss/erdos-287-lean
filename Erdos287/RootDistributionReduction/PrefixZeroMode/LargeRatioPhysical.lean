import Erdos287.RootDistributionReduction.PrefixZeroMode.LargeRatioFibre
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBFibreMean

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

/-- Large gcds of the original moving-window physical term, without requiring
either short column to be independent of the WF label. -/
theorem ratioGcdFibre_large_phi_mean_le (A B R J M r rPhi : ℕ)
    (hA : 0 < A) (hB : 0 < B) (S : Finset ℕ) (hS : S ⊆ Icc 1 R)
    {H : ℝ} (hH : 0 < H) (hlarge : ∀ t ∈ S, H ≤ (Nat.gcd (A * t) B : ℝ))
    (a b : ℕ → ℕ → ℂ) (ρ : ∀ t : ℕ, (ZMod (Nat.gcd (A * t) B))ˣ)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (ha : ∀ t ∈ S, ∀ n ∈ Icc 1 M, ‖a t n‖ ≤ K₁)
    (hb : ∀ t ∈ S, ∀ n ∈ Icc 1 M, ‖b t n‖ ≤ K₂)
    (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ) :
    (∑ t ∈ S, (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
      ‖∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) *
        ratioError (Icc 1 M) (Icc 1 M)
          (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ ((longScale * x) * n) : ℂ) * a t n)
          (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ ((longScale * x) * n) : ℂ) * b t n)
          (Nat.gcd (A * t) B) (ρ t)‖) ≤
      5 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 2) *
        (1 + Real.log R) ^ (2 ^ J) * (K₁ * K₂) * (2 * (M : ℝ) ^ 2 / H + M) := by
  let w : ℕ → ℝ := fun t ↦ (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ)
  let F : ℕ → ℝ → ℂ := fun t x ↦ ratioError (Icc 1 M) (Icc 1 M)
    (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ ((longScale * x) * n) : ℂ) * a t n)
    (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ ((longScale * x) * n) : ℂ) * b t n)
    (Nat.gcd (A * t) B) (ρ t)
  have hcont (t : ℕ) : Continuous (F t) := by
    apply continuous_ratioError_coefficients
    · intro n
      exact ((Complex.continuous_ofReal.comp
        ((typeILongCutoff_contDiff r w₁ L₁ R₁).continuous.comp
          ((continuous_const.mul continuous_id).mul continuous_const)))).mul continuous_const
    · intro n
      exact ((Complex.continuous_ofReal.comp
        ((typeILongCutoff_contDiff r w₂ L₂ R₂).continuous.comp
          ((continuous_const.mul continuous_id).mul continuous_const)))).mul continuous_const
  have hbound (x : ℝ) : (∑ t ∈ S, w t * ‖F t x‖) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 2) *
        (1 + Real.log R) ^ (2 ^ J) * (K₁ * K₂) * (2 * (M : ℝ) ^ 2 / H + M) := by
    apply ratioGcdFibre_large_mean_le A B R J M hA hB S hS hH hlarge
      (fun t n ↦ (typeILongCutoff r w₁ L₁ R₁ ((longScale * x) * n) : ℂ) * a t n)
      (fun t n ↦ (typeILongCutoff r w₂ L₂ R₂ ((longScale * x) * n) : ℂ) * b t n) ρ hK₁ hK₂
    · intro t ht n hn
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (typeILongCutoff_bounds r w₁ L₁ R₁ _).1]
      exact (mul_le_mul_of_nonneg_right (typeILongCutoff_bounds r w₁ L₁ R₁ _).2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using ha t ht n hn)
    · intro t ht n hn
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (typeILongCutoff_bounds r w₂ L₂ R₂ _).1]
      exact (mul_le_mul_of_nonneg_right (typeILongCutoff_bounds r w₂ L₂ R₂ _).2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hb t ht n hn)
  have hh := phi_integral_weighted_sum_norm_le S w (fun t ht ↦ by dsimp only [w]; positivity)
    F (fun t ht ↦ hcont t) rPhi (by positivity) (fun x hx ↦ hbound x)
  convert hh using 1 <;> ring

end

end Erdos287.PairPrimeMoment
