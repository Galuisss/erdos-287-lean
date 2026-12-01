import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeBlock

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sharedShortProductColumn

theorem sharedShortNatSquaredSource_zero (c v u r : ℕ) (Ns Hs : Finset ℕ) (base J : ℕ)
    (τ x y : ℝ) (scale : ℤ) :
    sharedShortNatSquaredSource c v u r Ns Hs base J (fun _ ↦ 0) τ x y scale = 0 := by
  have he := sharedShortNatSquaredSource_tag False c v u r Ns Hs base J (fun _ ↦ 0) τ x y scale
  simpa only [ite_false] using he

theorem sharedShortSmoothedProductSource_zero (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (u v : ℕ+) (K : Finset ℕ) (W : Finset ℤ) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortSmoothedProductSource ψ g D C u v K W Cs Ns Hs base J (fun _ ↦ 0) τ x y scale = 0 := by
  simp only [sharedShortSmoothedProductSource, sharedShortProductColumn_zero, zero_mul, sum_const_zero]

theorem sharedShortSmoothedProductSource_tag (p : Prop) [Decidable p]
    (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (u v : ℕ+) (K : Finset ℕ) (W : Finset ℤ) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortSmoothedProductSource ψ g D C u v K W Cs Ns Hs base J (fun n ↦ if p then β n else 0) τ x y scale =
      if p then sharedShortSmoothedProductSource ψ g D C u v K W Cs Ns Hs base J β τ x y scale else 0 := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, sharedShortSmoothedProductSource_zero]

end
end Erdos287.PairPrimeMoment
