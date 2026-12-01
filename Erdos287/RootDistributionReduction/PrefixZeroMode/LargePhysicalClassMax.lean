import Erdos287.RootDistributionReduction.PrefixZeroMode.PhysicalClassMax
import Erdos287.RootDistributionReduction.PrefixZeroMode.LargeRatioPhysical

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

theorem physical_class_max_large_fibre_bound (A B R J M r rPhi : ℕ)
    (hA : 0 < A) (hB : 0 < B) (S : Finset ℕ) (hS : S ⊆ Icc 1 R)
    {H : ℝ} (hH : 0 < H) (hlarge : ∀ t ∈ S, H ≤ (Nat.gcd (A * t) B : ℝ))
    (a b : ℕ → ℂ) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (ha : ∀ n ∈ Icc 1 M, ‖a n‖ ≤ K₁) (hb : ∀ n ∈ Icc 1 M, ‖b n‖ ≤ K₂)
    (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ) :
    (∑ t ∈ S, (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
      physicalProductRatioClassMax rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b (A * t) B) ≤
      5 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 2) *
        (1 + Real.log R) ^ (2 ^ J) * (K₁ * K₂) * (2 * (M : ℝ) ^ 2 / H + M) := by
  obtain ⟨ρ, hρ⟩ := finite_unit_class_maximizers (fun t ↦ Nat.gcd (A * t) B)
    (fun t ↦ Nat.gcd_pos_of_pos_right _ hB)
    (fun t ρ ↦ physicalProductRatioError rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b (A * t) B ρ)
  have he (t : ℕ) : physicalProductRatioClassMax rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b (A * t) B =
      ‖physicalProductRatioError rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ longScale a b (A * t) B (ρ t)‖ := (hρ t).symm
  simp_rw [he]
  have hh := ratioGcdFibre_large_phi_mean_le A B R J M r rPhi hA hB S hS hH hlarge
    (fun t n ↦ if n.Coprime (A * t) then a n else 0) (fun _t n ↦ if n.Coprime B then b n else 0)
    ρ hK₁ hK₂ (fun t ht n hn ↦ by split_ifs; exact ha n hn; simpa using hK₁)
    (fun t ht n hn ↦ by split_ifs; exact hb n hn; simpa using hK₂)
    w₁ L₁ R₁ w₂ L₂ R₂ longScale
  have heq (q : ℕ) (u w L R : ℝ) (a : ℕ → ℂ) :
      coprimeCoefficient q (smoothProductWindowCoefficient r w L R u a) =
        (fun n : ℕ ↦ (typeILongCutoff r w L R (u * n) : ℂ) * (if n.Coprime q then a n else 0)) := by
    funext n
    simp only [coprimeCoefficient, smoothProductWindowCoefficient, mul_ite, mul_zero]
  unfold physicalProductRatioError
  simp_rw [heq]
  exact hh

end

end Erdos287.PairPrimeMoment
