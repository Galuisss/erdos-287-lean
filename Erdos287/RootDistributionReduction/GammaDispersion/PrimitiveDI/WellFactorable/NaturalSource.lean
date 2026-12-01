import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ColumnTags
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalMerge

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortNatSquaredSource (c v u r : ℕ) (Ns Hs : Finset ℕ) (base J : ℕ)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℝ :=
  if hc : 0 < c then
    if hv : 0 < v then
      (sharedShortSquaredKernelSource ⟨c, hc⟩ ⟨v, hv⟩ u r Ns Hs (base * J) J β τ x y scale).re
    else 0
  else 0

theorem sharedShortNatSquaredSource_eq (c v : ℕ+) (u r : ℕ) (Ns Hs : Finset ℕ) (base J : ℕ)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortNatSquaredSource c v u r Ns Hs base J β τ x y scale =
      (sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re := by
  rcases c with ⟨c, hc⟩
  rcases v with ⟨v, hv⟩
  change sharedShortNatSquaredSource c v u r Ns Hs base J β τ x y scale = _
  rw [sharedShortNatSquaredSource, dif_pos hc, dif_pos hv]

theorem sharedShortNatSquaredSource_nonneg (c v u r : ℕ) (Ns Hs : Finset ℕ) (base J : ℕ)
    (hbase : 0 < base) (hJ : 0 < J) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    0 ≤ sharedShortNatSquaredSource c v u r Ns Hs base J β τ x y scale := by
  unfold sharedShortNatSquaredSource
  split_ifs with hc hv
  · exact sharedShortSquaredKernelSource_re_nonneg ⟨c, hc⟩ ⟨v, hv⟩ u r Ns Hs base J hbase hJ β τ x y scale
  · exact le_rfl
  · exact le_rfl

theorem sharedShortNatSquaredSource_tag (p : Prop) [Decidable p]
    (c v u r : ℕ) (Ns Hs : Finset ℕ) (base J : ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortNatSquaredSource c v u r Ns Hs base J (fun n ↦ if p then β n else 0) τ x y scale =
      if p then sharedShortNatSquaredSource c v u r Ns Hs base J β τ x y scale else 0 := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp]
    unfold sharedShortNatSquaredSource
    split_ifs with hc hv
    · exact congrArg Complex.re (sharedShortSquaredKernelSource_zero (⟨c, hc⟩ : ℕ+) (⟨v, hv⟩ : ℕ+) u r Ns Hs (base * J) J τ x y scale)
    · rfl
    · rfl

end
end Erdos287.PairPrimeMoment
