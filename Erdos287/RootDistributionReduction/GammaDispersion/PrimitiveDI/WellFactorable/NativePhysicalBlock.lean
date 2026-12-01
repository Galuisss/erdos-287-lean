import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Native

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

def sharedShortPhysicalBlock (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+)
    (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) : ℂ :=
  ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, B u v w *
    ∑ c ∈ Cs, g ((c : ℝ) / C) *
      ∑' r : ℤ, typeISecondNativeKernel c v u w r * ψ ((r : ℝ) / D)

theorem sharedShortPhysicalBlock_eq_blockCount (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ) (U V : Finset ℕ+)
    (W : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    sharedShortPhysicalBlock ψ g D C U V W Cs B = DIPoisson.blockCount ψ g D C U V W Cs B := by
  unfold sharedShortPhysicalBlock DIPoisson.blockCount DIPoisson.blockCells
  simp only [sum_product]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  rw [mul_sum]
  apply sum_congr rfl
  intro c hc
  rw [← typeISecondCellCount_eq_unmasked, typeISecondCellCount_eq]

end

end Erdos287.PairPrimeMoment
