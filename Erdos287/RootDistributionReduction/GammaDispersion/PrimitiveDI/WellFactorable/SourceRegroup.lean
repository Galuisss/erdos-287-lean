import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Columns
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrequencyPush

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedShortSquaredKernelSource (c v : ℕ+) (u r : ℕ) (N H : Finset ℕ) (D J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) : ℂ :=
  ∑ p ∈ typeIISharedPairs N D, ∑ hp ∈ typeIISharedPairs H J,
    sharedShortPairWeight β τ z y p.1 p.2 hp *
      (Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (scale * hp.1)
        (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (p.1 : ZMod (DIPoisson.cellModulus v c))) *
      star (Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (scale * hp.2)
        (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (p.2 : ZMod (DIPoisson.cellModulus v c)))))

theorem sharedShortDetColumn_kernel_pairing (c v : ℕ+) (u r n n' : ℕ)
    (H : Finset ℕ) (J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (W : Finset ℤ)
    (hW : ∀ hp ∈ typeIISharedPairs H J, scale * typeIISharedDeterminant n n' hp ∈ W) :
    (∑ w ∈ W, sharedShortDetColumn H J β τ z y n n' scale w *
      typeISecondNativeKernel c v (u * n * n') w r) =
    ∑ hp ∈ typeIISharedPairs H J, sharedShortPairWeight β τ z y n n' hp *
      (Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (scale * hp.1)
        (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (n : ZMod (DIPoisson.cellModulus v c))) *
      star (Kloosterman.reciprocalPhase (DIPoisson.cellModulus v c) (scale * hp.2)
        (((u * r : ℕ) : ZMod (DIPoisson.cellModulus v c)) * (n' : ZMod (DIPoisson.cellModulus v c))))) := by
  simp only [sharedShortDetColumn]
  rw [finiteFrequencyCoefficient_pairing _ _ _ _ _ hW]
  apply sum_congr rfl
  intro hp hhp
  rw [sharedWF_reciprocal_square_eq_secondNativeKernel]
  rfl

theorem sharedShortSquaredKernelSource_eq_productColumns (c v : ℕ+) (u r : ℕ)
    (N H : Finset ℕ) (D J : ℕ) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ)
    (K : Finset ℕ) (W : Finset ℤ)
    (hK : ∀ p ∈ typeIISharedPairs N D, p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs N D, ∀ hp ∈ typeIISharedPairs H J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    sharedShortSquaredKernelSource c v u r N H D J β τ z y scale =
      ∑ k ∈ K, ∑ w ∈ W, sharedShortProductColumn N H D J β τ z y scale k w *
        typeISecondNativeKernel c v (u * k) w r := by
  symm
  calc
    _ = ∑ k ∈ K, ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
        ∑ w ∈ W, sharedShortDetColumn H J β τ z y p.1 p.2 scale w *
          typeISecondNativeKernel c v (u * (p.1 * p.2)) w r := by
      apply sum_congr rfl
      intro k hk
      simp only [sharedShortProductColumn, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ typeIISharedPairs N D,
        ∑ w ∈ W, sharedShortDetColumn H J β τ z y p.1 p.2 scale w *
          typeISecondNativeKernel c v (u * (p.1 * p.2)) w r :=
      sum_fiberwise_of_maps_to hK _
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      simpa only [Nat.mul_assoc] using
        sharedShortDetColumn_kernel_pairing c v u r p.1 p.2 H J β τ z y scale W (hW p hp)

end

end Erdos287.PairPrimeMoment
