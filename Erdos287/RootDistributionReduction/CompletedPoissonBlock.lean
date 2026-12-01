import Erdos287.RootDistributionReduction.PoissonBlockFunctional
import Erdos287.RootDistributionReduction.GeometricFrequencyBoxes
import Erdos287.RootDistributionReduction.ActualGeometricLogTest

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero
attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem dyadic_source_budget_M26 {N M : ℝ} (h : ℤ) (b : ℤ) (L : ℕ) (ε : ℤ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hh : h ≠ 0) (hb : 0 < b) (hL : L ≠ 0)
    (hε : ε * (h.natAbs : ℤ) = h) {ν : ℕ × ℕ × ℕ}
    (hν : geometricFrequencyBoxIndex h b L = ν)
    (hf : |M * (h : ℝ) / (L : ℝ)| ≤ N ^ (2 * DITail.omega)) :
    (∫ ξ : ℂ, N ^ (4 * DITail.omega) * (1 + |ξ.re|) ^ (6 : ℕ) *
      ‖poissonPlaneDensity DICutoff.order
        (poissonBlockFrequency (M * ε) ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) /
          poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2)) ξ‖) ≤
        N ^ (40 * DITail.omega) := by
  have hr := geometricFrequencyBox_rectangular hh hb hL hν
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  apply poissonBlock_source_budget_M26 hN (by positivity) (by positivity) (by positivity)
    hr.1.1 hLR hr.2.2.2
  have hhcast : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by simp
  have hεR : (ε : ℝ) * (h.natAbs : ℝ) = (h : ℝ) := by
    have he := congrArg (fun z : ℤ ↦ (z : ℝ)) hε
    simpa only [Int.cast_mul, Int.cast_natCast] using he
  have he : (M * (ε : ℝ)) * |(h : ℝ)| / (L : ℝ) = M * h / (L : ℝ) := by
    rw [← hhcast, mul_assoc, hεR]
  simpa only [he] using hf

theorem completed_block_Y_large_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊) (hne : h ≠ 0)
    (m₁ : ZMod q₁) (m₂ : ZMod q₂)
    (hb : 0 < completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂) {ν : ℕ × ℕ × ℕ}
    (hν : geometricFrequencyBoxIndex h (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂)
      (Nat.lcm q₁ q₂) = ν) :
    100 * Real.exp 3 ≤ poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2) := by
  rw [← poissonDyadicY_fixed_on_box hν]
  apply poissonDyadicY_large_of_small_argument (Int.natAbs_ne_zero.mpr hne)
    (Nat.ne_zero_of_lt (Int.pos_iff_toNat_pos.mp hb)) (NeZero.ne _)
  have hhcast : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by simp
  have hbcast : ((completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂).toNat : ℝ) =
      (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb.le
  have hbR : (0 : ℝ) ≤ (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ℝ) := by exact_mod_cast hb.le
  simpa only [hhcast, hbcast, abs_mul, abs_of_nonneg hbR] using
    completed_trace_argument_strong_M26 hN q₁ q₂ c₁ c₂ hM hL hh m₁ m₂

theorem completed_block_source_budget_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    {h : ℤ} (hne : h ≠ 0) (m₁ : ZMod q₁) (m₂ : ZMod q₂)
    (hb : 0 < completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂) (ε : ℤ)
    (hε : ε * (h.natAbs : ℤ) = h) {ν : ℕ × ℕ × ℕ}
    (hν : geometricFrequencyBoxIndex h (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂)
      (Nat.lcm q₁ q₂) = ν) (hf : rootSmallArgument N M q₁ q₂ h) :
    (∫ ξ : ℂ, N ^ (4 * DITail.omega) * (1 + |ξ.re|) ^ (6 : ℕ) *
      ‖poissonPlaneDensity DICutoff.order
        (poissonBlockFrequency (M * ε) ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) /
          poissonBlockY ((2 : ℝ) ^ ν.1) ((2 : ℝ) ^ ν.2.1) ((2 : ℝ) ^ ν.2.2)) ξ‖) ≤
        N ^ (40 * DITail.omega) := by
  apply dyadic_source_budget_M26 h _ _ ε hN hne hb (NeZero.ne _) hε hν
  simpa only [rootSmallArgument, div_mul_eq_mul_div] using hf

end

end Erdos287.PairPrimeMoment
