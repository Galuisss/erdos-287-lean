import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalGrid
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalPhysicalKernel
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativePhysicalBlock

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] typeISecondNativeKernel sharedShortNatPhysicalKernel

theorem sharedShortPhysicalBlock_eq_nat_grid (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (U V : Finset ℕ) (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ → ℕ → ℤ → ℂ)
    (hB : ∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, B u v w ≠ 0 → 0 < u ∧ 0 < v) :
    sharedShortPhysicalBlock ψ g D C ((U.filter (0 < ·)).subtype (0 < ·))
        ((V.filter (0 < ·)).subtype (0 < ·)) W Cs (fun u v w ↦ B u v w) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W,
        B u v w * sharedShortNatPhysicalKernel ψ g D C Cs u v w := by
  let F (u v : ℕ) (w : ℤ) := B u v w * sharedShortNatPhysicalKernel ψ g D C Cs u v w
  calc
    _ = ∑ u ∈ ((U.filter (0 < ·)).subtype (0 < ·) : Finset ℕ+),
        ∑ v ∈ ((V.filter (0 < ·)).subtype (0 < ·) : Finset ℕ+), ∑ w ∈ W, F u v w := by
      unfold sharedShortPhysicalBlock
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro w hw
      exact congrArg (fun z : ℂ ↦ B u v w * z) (sharedShortNatPhysicalKernel_eq ψ g D C Cs u v w).symm
    _ = ∑ u ∈ U.filter (0 < ·), ∑ v ∈ V.filter (0 < ·), ∑ w ∈ W, F u v w :=
      sharedShort_pnat_grid_sum _ _ W (fun u hu ↦ (mem_filter.mp hu).2) (fun v hv ↦ (mem_filter.mp hv).2) F
    _ = _ := (sharedShort_nat_grid_positive_filter U V W F (by
      intro u hu v hv w hw hne
      exact hB u hu v hv w hw (mul_ne_zero_iff.mp hne).1)).symm

end
end Erdos287.PairPrimeMoment
