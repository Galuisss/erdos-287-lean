import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalSmoothingFinite
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeBlock
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalMerge
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Cutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

def sharedShortPhysicalCutoffMass (D₀ C : ℝ) (u v : ℕ+) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℝ :=
  ∑ c ∈ Cs, DICutoff.phi DICutoff.order ((c : ℝ) / C) *
    ∑ r ∈ Icc 0 ⌈5 * D₀⌉₊, DICutoff.phi DICutoff.order ((r : ℝ) / D₀) *
      (sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re

theorem sharedShortSmoothedProductSource_phi_eq_finite
    {D₀ : ℝ} (hD₀ : 0 < D₀) (C : ℝ) (u v : ℕ+) (K : Finset ℕ) (W : Finset ℤ) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hK : ∀ p ∈ typeIISharedPairs Ns (base * J), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (base * J), ∀ hp ∈ typeIISharedPairs Hs J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D₀ C u v K W Cs Ns Hs (base * J) J β τ x y scale =
      ∑ c ∈ Cs, (DICutoff.phi DICutoff.order ((c : ℝ) / C) : ℂ) *
        ∑ r ∈ Icc 0 ⌈5 * D₀⌉₊, (DICutoff.phi DICutoff.order ((r : ℝ) / D₀) : ℂ) *
          sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale := by
  unfold sharedShortSmoothedProductSource
  simp_rw [typeISecondNativeKernel_cutoff_finite_nat hD₀, ← typeISecondNativeKernel_nat,
    DICutoff.schwartzPhi_apply]
  simp only [mul_sum]
  rw [sharedShort_four_sum_swap]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro r hr
  rw [sharedShortSquaredKernelSource_eq_productColumns c v (u : ℕ) r Ns Hs (base * J) J β τ x y scale K W hK hW]
  simp only [mul_sum]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro w hw
  ring

theorem sharedShortSmoothedProductSource_phi_re
    {D₀ : ℝ} (hD₀ : 0 < D₀) (C : ℝ) (u v : ℕ+) (K : Finset ℕ) (W : Finset ℤ) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hK : ∀ p ∈ typeIISharedPairs Ns (base * J), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (base * J), ∀ hp ∈ typeIISharedPairs Hs J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D₀ C u v K W Cs Ns Hs (base * J) J β τ x y scale).re =
      sharedShortPhysicalCutoffMass D₀ C u v Cs Ns Hs base J β τ x y scale := by
  rw [sharedShortSmoothedProductSource_phi_eq_finite hD₀ C u v K W Cs Ns Hs base J β τ x y scale hK hW]
  simp only [sharedShortPhysicalCutoffMass, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]

end
end Erdos287.PairPrimeMoment
