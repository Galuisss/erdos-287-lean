import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.Dictionary
import Erdos287.RootDistributionReduction.PrefixZeroMode.SqrtBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIIShared_small_pair_physical_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (A B S r rPhi : ℕ) (hA : 0 < A) (hB : 0 < B) (hS : 0 < S)
    (C : Finset ℕ) (hCS : ∀ s ∈ C, S ≤ s)
    {w M : ℝ} (hw : 0 < w) (hM : 0 ≤ M) (L R : ℝ) :
    (∑ s ∈ C.filter (fun s => Nat.gcd A B * s ≤ H),
      (M / (Nat.lcm (A * s) (B * s) : ℝ)) *
        physicalProductRatioClassMax rPhi r ⌊2 * V⌋₊ w L R w L R M
          (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * s) (B * s)) ≤
      (60 * M * V ^ 2 / ((S : ℝ) * Nat.lcm A B)) * (B.divisors.card : ℝ) *
        (2 + v) ^ 65552 * (1 + Real.log H) ^ 2 * Real.exp (-Real.sqrt v / 4) := by
  classical
  let T := C.filter fun s => Nat.gcd A B * s ≤ H
  have hs := typeIIShared_physical_self_common_short hk U j a box selection e hmax hv hVlower hVupper
    hprod hbox H 0 hH A B S r rPhi hA hB hS T
    (fun s hs => hCS s (mem_filter.mp hs).1) (fun s hs => (mem_filter.mp hs).2) hw hw hM L R L R
  norm_num only [Nat.mul_zero, Nat.zero_add, Nat.pow_one, pow_zero] at hs
  have hX : (1 : ℝ) ≤ (2 + v) ^ (65552 : ℕ) := one_le_pow₀ (by linarith only [hv])
  have hY : (1 : ℝ) ≤ (1 + Real.log H) ^ (2 : ℕ) :=
    one_le_pow₀ (by linarith only [Real.log_natCast_nonneg H])
  have hroot := weighted_b2_sqrt_budget (B.divisors.card : ℝ) V
    ((2 + v) ^ (65552 : ℕ)) ((1 + Real.log H) ^ (2 : ℕ)) (Real.sqrt v)
    (Nat.cast_nonneg _) hX hY
  calc
    _ = M * ∑ s ∈ T, ((1 : ℝ) / (Nat.lcm (A * s) (B * s) : ℝ)) *
        physicalProductRatioClassMax rPhi r ⌊2 * V⌋₊ w L R w L R M
          (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * s) (B * s) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      ring
    _ ≤ M * ((5 / ((S : ℝ) * Nat.lcm A B)) * Real.sqrt
        (108 * (B.divisors.card : ℝ) ^ 2 * V ^ 4 * (2 + v) ^ 65552 *
          (1 + Real.log H) ^ 2 * Real.exp (-Real.sqrt v / 2))) :=
      mul_le_mul_of_nonneg_left hs hM
    _ ≤ M * ((5 / ((S : ℝ) * Nat.lcm A B)) *
        (12 * (B.divisors.card : ℝ) * V ^ 2 * (2 + v) ^ 65552 *
          (1 + Real.log H) ^ 2 * Real.exp (-Real.sqrt v / 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot (by positivity)) hM
    _ = _ := by
      generalize (2 + v) ^ (65552 : ℕ) = X
      generalize (1 + Real.log H) ^ (2 : ℕ) = Y
      ring

end
end Erdos287.PairPrimeMoment
