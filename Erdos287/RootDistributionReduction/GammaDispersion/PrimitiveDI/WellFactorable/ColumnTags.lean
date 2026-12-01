import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SourceRegroup

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortSquaredKernelSource_zero (c v : ℕ+) (u r : ℕ)
    (Ns Hs : Finset ℕ) (D J : ℕ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortSquaredKernelSource c v u r Ns Hs D J (fun _ ↦ 0) τ x y scale = 0 := by
  simp only [sharedShortSquaredKernelSource, sharedShortPairWeight, sharedShortFourierColumn,
    zero_mul, star_zero, mul_zero, sum_const_zero]

theorem sharedShortProductColumn_zero (Ns Hs : Finset ℕ) (D J : ℕ) (τ x y : ℝ)
    (scale : ℤ) (k : ℕ) (w : ℤ) :
    sharedShortProductColumn Ns Hs D J (fun _ ↦ 0) τ x y scale k w = 0 := by
  simp only [sharedShortProductColumn, sharedShortDetColumn, finiteFrequencyCoefficient,
    sharedShortPairWeight, sharedShortFourierColumn, zero_mul, star_zero, mul_zero, sum_const_zero]

theorem sharedShortSquaredKernelSource_tag (p : Prop) [Decidable p] (c v : ℕ+) (u r : ℕ)
    (Ns Hs : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortSquaredKernelSource c v u r Ns Hs D J (fun n ↦ if p then β n else 0) τ x y scale =
      if p then sharedShortSquaredKernelSource c v u r Ns Hs D J β τ x y scale else 0 := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, sharedShortSquaredKernelSource_zero]

theorem sharedShortProductColumn_tag (p : Prop) [Decidable p] (Ns Hs : Finset ℕ) (D J : ℕ)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) (k : ℕ) (w : ℤ) :
    sharedShortProductColumn Ns Hs D J (fun n ↦ if p then β n else 0) τ x y scale k w =
      if p then sharedShortProductColumn Ns Hs D J β τ x y scale k w else 0 := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, sharedShortProductColumn_zero]

end
end Erdos287.PairPrimeMoment
