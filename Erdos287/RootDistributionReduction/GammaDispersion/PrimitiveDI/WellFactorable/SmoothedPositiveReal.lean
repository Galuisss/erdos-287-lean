import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalSmoothingBound

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

theorem sharedShortSquaredKernelSource_eq_real (c v : ℕ+) (u r : ℕ) (Ns Hs : Finset ℕ)
    (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale =
      ((sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re : ℂ) := by
  rw [sharedShortSquaredKernelSource_eq_class_squares c v u r Ns Hs base J hbase hJ]
  simp only [Complex.ofReal_re]

theorem sharedShortSmoothedProductSource_phi_eq_real_mass
    {D : ℝ} (hD : 0 < D) (C : ℝ) (u v : ℕ+) (K : Finset ℕ) (W : Finset ℤ) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hK : ∀ p ∈ typeIISharedPairs Ns (base * J), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (base * J), ∀ hp ∈ typeIISharedPairs Hs J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C u v K W Cs Ns Hs (base * J) J β τ x y scale =
      (sharedShortPhysicalCutoffMass D C u v Cs Ns Hs base J β τ x y scale : ℂ) := by
  rw [sharedShortSmoothedProductSource_phi_eq_finite hD C u v K W Cs Ns Hs base J β τ x y scale hK hW]
  simp only [sharedShortPhysicalCutoffMass, complex_finset_sum, Complex.ofReal_mul]
  apply sum_congr rfl
  intro c hc
  apply congrArg ((DICutoff.phi DICutoff.order ((c : ℝ) / C) : ℂ) * ·)
  apply sum_congr rfl
  intro r hr
  exact congrArg ((DICutoff.phi DICutoff.order ((r : ℝ) / D) : ℂ) * ·)
    (sharedShortSquaredKernelSource_eq_real c v u r Ns Hs base J hbase hJ β τ x y scale)

theorem sharedShortSmoothedProductSource_phi_norm_eq_mass
    {D : ℝ} (hD : 0 < D) (C : ℝ) (u v : ℕ+) (K : Finset ℕ) (W : Finset ℤ) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hK : ∀ p ∈ typeIISharedPairs Ns (base * J), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (base * J), ∀ hp ∈ typeIISharedPairs Hs J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    ‖sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
      D C u v K W Cs Ns Hs (base * J) J β τ x y scale‖ =
      sharedShortPhysicalCutoffMass D C u v Cs Ns Hs base J β τ x y scale := by
  rw [sharedShortSmoothedProductSource_phi_eq_real_mass hD C u v K W Cs Ns Hs base J hbase hJ β τ x y scale hK hW]
  exact Complex.norm_of_nonneg (sharedShortPhysicalCutoffMass_nonneg D C u v Cs Ns Hs base J hbase hJ β τ x y scale)

theorem sharedShort_sum_norm_eq_norm_sum_of_real_nonneg {ι : Type*} (I : Finset ι) (F : ι → ℂ) (E : ι → ℝ)
    (hF : ∀ i ∈ I, F i = (E i : ℂ)) (hE : ∀ i ∈ I, 0 ≤ E i) :
    (∑ i ∈ I, ‖F i‖) = ‖∑ i ∈ I, F i‖ := by
  have hs : (∑ i ∈ I, F i) = ((∑ i ∈ I, E i : ℝ) : ℂ) := by
    rw [complex_finset_sum]
    exact sum_congr rfl hF
  rw [hs, Complex.norm_of_nonneg (sum_nonneg hE)]
  apply sum_congr rfl
  intro i hi
  rw [hF i hi]
  exact Complex.norm_of_nonneg (hE i hi)

end
end Erdos287.PairPrimeMoment
