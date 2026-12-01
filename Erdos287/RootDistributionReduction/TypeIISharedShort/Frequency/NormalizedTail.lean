import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.PairTail
import Erdos287.RootDistributionReduction.GammaDispersion.WindowL1

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem typeIIShared_pair_product_normalized_tail
    (rPhi r j : ℕ) (hj : 2 ≤ j) (hjPhi : j ≤ rPhi + 1) (hjr : j ≤ r + 1)
    {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ)
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) {H : ℝ} (hH : 2 ≤ H) :
    let ψ := pairProductSchwartz rPhi r hM w L R w L R m n
    ‖(∑' h : ℤ, if h = 0 then 0 else pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
        if h = 0 then 0 else pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h‖ ≤
      20 * M / (Nat.lcm q₁ q₂ : ℝ) * H *
        (pairWindowDerivativeScale rPhi r M w m n * (Nat.lcm q₁ q₂ : ℝ) / (M * H)) ^ j := by
  dsimp only
  have hder := pairProductSchwartz_normalized_l1 rPhi r j hjPhi hjr hM hw L R m n
  have hder' : (∫ x : ℝ,
      ‖iteratedDeriv j (pairProductSchwartz rPhi r hM w L R w L R m n : ℝ → ℂ) x‖) ≤
      5 * M * (pairWindowDerivativeScale rPhi r M w m n) ^ j / M ^ j :=
    (le_div_iff₀ (pow_pos hM j)).mpr (by simpa only [mul_comm] using hder)
  apply (typeIIShared_pair_square_nonzero_tail _ q₁ q₂ c₁ c₂ m n hc₁ hc₂ j hj hH).trans
  calc
    _ ≤ 4 * (Nat.lcm q₁ q₂ : ℝ)⁻¹ *
        (5 * M * (pairWindowDerivativeScale rPhi r M w m n) ^ j / M ^ j) *
          ((Nat.lcm q₁ q₂ : ℝ) / H) ^ j * H := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hder' (by positivity))
          (by positivity)) (by linarith only [hH])
    _ = _ := by
      simp only [div_pow, mul_pow, mul_inv_rev]
      ring

end
end Erdos287.PairPrimeMoment
