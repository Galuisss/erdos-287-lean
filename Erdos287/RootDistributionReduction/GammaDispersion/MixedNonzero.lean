import Erdos287.RootDistributionReduction.GammaDispersion.ProgressionCount
import Erdos287.RootDistributionReduction.GammaDispersion.Nonzero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform ArithmeticFunction.Moebius

attribute [local instance] lcmNeZero

theorem pairMixedNonzero_moebius (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] :
    (∑' h : ℤ, if h = 0 then 0 else
      pairDispersionFrequency (true, false) ψ q₁ q₂ c₁ c₂ m n h) =
      (q₂.totient : ℂ)⁻¹ * (if n.Coprime q₂ then 1 else 0) *
        ∑ d ∈ q₂.divisors, (μ d : ℂ) *
          periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂) (mixedDivisorResidue q₁ q₂ c₁ m d) := by
  have hs (d : ℕ) : Summable (fun h : ℤ ↦
      (μ d : ℂ) * (if h = 0 then 0 else mixedDivisorFrequency ψ q₁ q₂ c₁ m d h)) :=
    (summable_nonzero_frequency (periodicSchwartzFrequency_summable ψ _ _)).mul_left _
  calc
    _ = ∑' h : ℤ, (q₂.totient : ℂ)⁻¹ * (if n.Coprime q₂ then 1 else 0) *
        ∑ d ∈ q₂.divisors, (μ d : ℂ) * (if h = 0 then 0 else mixedDivisorFrequency ψ q₁ q₂ c₁ m d h) := by
      apply tsum_congr
      intro h
      by_cases hh : h = 0
      · simp only [hh, ite_true, mul_zero, sum_const_zero]
      · simp only [hh, ite_false, pairMixedFrequency_moebius]
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun d hd ↦ hs d)]
      simp only [tsum_mul_left, periodicSchwartzNonzero, mixedDivisorFrequency]

theorem mixedDivisorNonzero_zero_of_not_coprime (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ m d : ℕ) [NeZero q₁] [NeZero q₂]
    (hc : c₁.Coprime q₁) (hdq : ¬ d.Coprime q₁) :
    periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂) (mixedDivisorResidue q₁ q₂ c₁ m d) = 0 := by
  unfold periodicSchwartzNonzero periodicSchwartzFrequency
  simp only [mixedDivisorResidue_zero_of_not_coprime q₁ q₂ c₁ m d hc hdq,
    mul_zero, sum_const_zero, ite_self, tsum_zero]

theorem mixedDivisorNonzero_zero_of_nonunit (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ m d : ℕ) [NeZero q₁] [NeZero q₂]
    (hc : c₁.Coprime q₁) (hm : ¬ m.Coprime q₁) :
    periodicSchwartzNonzero ψ (Nat.lcm q₁ q₂) (mixedDivisorResidue q₁ q₂ c₁ m d) = 0 := by
  have hz (z : ZMod (Nat.lcm q₁ q₂)) : mixedDivisorResidue q₁ q₂ c₁ m d z = 0 := by
    unfold mixedDivisorResidue productResidueCount
    split_ifs with hdu hroot
    · exact (hm ((ZMod.isUnit_iff_coprime m q₁).mp
        (isUnit_of_mul_isUnit_right (hroot.symm ▸ (ZMod.isUnit_iff_coprime c₁ q₁).mpr hc)))).elim
    all_goals rfl
  unfold periodicSchwartzNonzero periodicSchwartzFrequency
  simp only [hz, mul_zero, sum_const_zero, ite_self, tsum_zero]

end

end Erdos287.PairPrimeMoment
