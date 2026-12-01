import Erdos287.RootDistributionReduction.PrefixZeroMode.FullPhysicalFibre
import Erdos287.RootDistributionReduction.PrefixZeroMode.PhysicalLabelMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIIShared_large_label_fibre_bound (F s a₁ a₂ r₂ R₁ E J H rPhi r Mshort : ℕ)
    (hF : 0 < F) (hs0 : 0 < s) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) (hH : 0 < H)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (w L R : ℝ) (β : ℕ → ℂ)
    (hβ : ∀ n ∈ Icc 1 Mshort, ‖β n‖ ≤ K) :
    (∑ r₁ ∈ (Icc 1 R₁).filter (fun r₁ => H < Nat.gcd (F * s * a₁ * r₁) (F * s * a₂ * r₂)),
      zeroModeLabelPairKernel (F * s) E J rPhi r Mshort M w L R β (a₁, r₁) (a₂, r₂)) ≤
      (M * (1 + Real.log R₁) ^ (2 ^ (J + 1)) *
        (5 * (K * K) * (2 * (Mshort : ℝ) ^ 2 / H + Mshort))) *
      ((s.divisors.card : ℝ) ^ (2 * J) * (a₁.divisors.card : ℝ) ^ E *
        (a₂.divisors.card : ℝ) ^ E * (r₂.divisors.card : ℝ) ^ J *
          ((F * s * a₂ * r₂).divisors.card : ℝ) ^ (2 * J + 3) * Nat.gcd a₁ (a₂ * r₂) /
            ((F : ℝ) * s * a₁ * a₂ * r₂)) := by
  let A := F * s * a₁
  let B := F * s * a₂ * r₂
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos hF hs0) ha₁
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hF hs0) ha₂) hr₂
  let T := (Icc 1 R₁).filter fun t => H < Nat.gcd (A * t) B
  have hl := physical_class_max_large_fibre_bound A B R₁ J Mshort r rPhi hA hB
    T (filter_subset _ _) (by exact_mod_cast hH : (0 : ℝ) < H)
    (fun t ht => by exact_mod_cast (mem_filter.mp ht).2.le) β β hK hK hβ hβ w L R w L R M
  have hcost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fibre_cost_mono A B R₁ J hB) (by norm_num : (0 : ℝ) ≤ 5))
      (mul_nonneg hK hK)) (by positivity : 0 ≤ 2 * (Mshort : ℝ) ^ 2 / H + Mshort)
  have hl' := hl.trans (by simpa only [mul_assoc] using hcost)
  let W := M * ((a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E *
    (r₂.divisors.card : ℝ) ^ J)
  have hh := mul_le_mul_of_nonneg_left hl' (show 0 ≤ W by dsimp only [W]; positivity)
  have hτ : (1 : ℝ) ≤ (s.divisors.card : ℝ) ^ (2 * J) :=
    one_le_pow₀ (by exact_mod_cast one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hs0.ne'⟩)
  have hh' := hh.trans (le_mul_of_one_le_left (by positivity) hτ)
  rw [mul_sum] at hh'
  convert hh' using 1
  · apply sum_congr rfl
    intro r₁ hr₁
    dsimp only [zeroModeLabelPairKernel, W, A, B]
    ring
  · dsimp only [A, B, W]
    rw [common_base_gcd_ratio (F * s) a₁ a₂ r₂ (Nat.mul_pos hF hs0)]
    simp only [Nat.cast_mul]
    ring

end
end Erdos287.PairPrimeMoment
