import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalSmoothingIdentity
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Index

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

theorem sharedShortPhysicalCutoffMass_nonneg (D₀ C : ℝ) (u v : ℕ+) (Cs : Finset ℕ+)
    (Ns Hs : Finset ℕ) (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    0 ≤ sharedShortPhysicalCutoffMass D₀ C u v Cs Ns Hs base J β τ x y scale := by
  apply sum_nonneg
  intro c hc
  apply mul_nonneg (DICutoff.phi_bounds _ _).1
  apply sum_nonneg
  intro r hr
  exact mul_nonneg (DICutoff.phi_bounds _ _).1
    (sharedShortSquaredKernelSource_re_nonneg c v u r Ns Hs base J hbase hJ β τ x y scale)

theorem sharedShortSquaredKernelSource_box_le_smoothed
    {D₀ C : ℝ} (hD₀ : 0 < D₀) (hC : 0 < C) (u v : ℕ+)
    (Rphys : Finset ℕ) (Cphys : Finset ℕ+) (Ns Hs K : Finset ℕ) (W : Finset ℤ)
    (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hRphys : ∀ r ∈ Rphys, D₀ ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D₀)
    (hCphys : ∀ c ∈ Cphys, C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 4 * C)
    (hK : ∀ p ∈ typeIISharedPairs Ns (base * J), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (base * J), ∀ hp ∈ typeIISharedPairs Hs J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ r ∈ Rphys, ∑ c ∈ Cphys,
      (sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re) ≤
      (sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D₀ C u v K W (typeISecondCompactPNats C) Ns Hs (base * J) J β τ x y scale).re := by
  have hRsub : Rphys ⊆ Icc 0 ⌈5 * D₀⌉₊ := by
    intro r hr
    have he : (r : ℝ) ≤ ⌈5 * D₀⌉₊ :=
      (hRphys r hr).2.trans ((by linarith only [hD₀] : 4 * D₀ ≤ 5 * D₀).trans (Nat.le_ceil _))
    exact mem_Icc.mpr ⟨Nat.zero_le _, by exact_mod_cast he⟩
  have hCsub : Cphys ⊆ typeISecondCompactPNats C := by
    intro c hc
    have he : (c : ℝ) ≤ ⌈5 * C⌉₊ :=
      (hCphys c hc).2.trans ((by linarith only [hC] : 4 * C ≤ 5 * C).trans (Nat.le_ceil _))
    exact mem_subtype.mpr (mem_Icc.mpr ⟨c.pos, by exact_mod_cast he⟩)
  rw [sharedShortSmoothedProductSource_phi_re hD₀ C u v K W _ Ns Hs base J β τ x y scale hK hW]
  apply sharedShort_two_cutoff_extend Rphys _ Cphys _ hRsub hCsub
  · intro r hr
    exact (DICutoff.phi_bounds _ _).1
  · intro c hc
    exact (DICutoff.phi_bounds _ _).1
  · intro r hr
    apply DICutoff.phi_eq_one
    exact Set.mem_Icc.mpr ⟨(le_div_iff₀ hD₀).mpr (by simpa only [one_mul] using (hRphys r hr).1),
      (div_le_iff₀ hD₀).mpr (hRphys r hr).2⟩
  · intro c hc
    apply DICutoff.phi_eq_one
    exact Set.mem_Icc.mpr ⟨(le_div_iff₀ hC).mpr (by simpa only [one_mul] using (hCphys c hc).1),
      (div_le_iff₀ hC).mpr (hCphys c hc).2⟩
  · intro r hr c hc
    exact sharedShortSquaredKernelSource_re_nonneg c v u r Ns Hs base J hbase hJ β τ x y scale

theorem sharedShortSquaredKernelSource_box_le_smoothed_norm
    {D₀ C : ℝ} (hD₀ : 0 < D₀) (hC : 0 < C) (u v : ℕ+)
    (Rphys : Finset ℕ) (Cphys : Finset ℕ+) (Ns Hs K : Finset ℕ) (W : Finset ℤ)
    (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hRphys : ∀ r ∈ Rphys, D₀ ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D₀)
    (hCphys : ∀ c ∈ Cphys, C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 4 * C)
    (hK : ∀ p ∈ typeIISharedPairs Ns (base * J), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (base * J), ∀ hp ∈ typeIISharedPairs Hs J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ r ∈ Rphys, ∑ c ∈ Cphys,
      (sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re) ≤
      ‖sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D₀ C u v K W (typeISecondCompactPNats C) Ns Hs (base * J) J β τ x y scale‖ :=
  (sharedShortSquaredKernelSource_box_le_smoothed hD₀ hC u v Rphys Cphys Ns Hs K W base J hbase hJ β τ x y scale
    hRphys hCphys hK hW).trans (Complex.re_le_norm _)

theorem sharedShortSquaredKernelSource_wide_box_le_two_smoothed_norm
    {D₀ C : ℝ} (hD₀ : 0 < D₀) (hC : 0 < C) (u v : ℕ+)
    (Rphys : Finset ℕ) (Cphys : Finset ℕ+) (Ns Hs K : Finset ℕ) (W : Finset ℤ)
    (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J) (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ)
    (hRphys : ∀ r ∈ Rphys, D₀ ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D₀)
    (hCphys : ∀ c ∈ Cphys, C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 8 * C)
    (hK : ∀ p ∈ typeIISharedPairs Ns (base * J), p.1 * p.2 ∈ K)
    (hW : ∀ p ∈ typeIISharedPairs Ns (base * J), ∀ hp ∈ typeIISharedPairs Hs J,
      scale * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ r ∈ Rphys, ∑ c ∈ Cphys,
      (sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re) ≤
      ‖sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D₀ C u v K W (typeISecondCompactPNats C) Ns Hs (base * J) J β τ x y scale‖ +
      ‖sharedShortSmoothedProductSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D₀ (2 * C) u v K W (typeISecondCompactPNats (2 * C)) Ns Hs (base * J) J β τ x y scale‖ := by
  let Clo := Cphys.filter (fun c : ℕ+ ↦ (c : ℝ) ≤ 4 * C)
  let Chi := Cphys.filter (fun c : ℕ+ ↦ ¬(c : ℝ) ≤ 4 * C)
  have he : (∑ r ∈ Rphys, ∑ c ∈ Cphys,
      (sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re) =
      (∑ r ∈ Rphys, ∑ c ∈ Clo,
        (sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re) +
      ∑ r ∈ Rphys, ∑ c ∈ Chi,
        (sharedShortSquaredKernelSource c v u r Ns Hs (base * J) J β τ x y scale).re := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    exact (sum_filter_add_sum_filter_not Cphys (fun c : ℕ+ ↦ (c : ℝ) ≤ 4 * C) _).symm
  rw [he]
  apply add_le_add
  · apply sharedShortSquaredKernelSource_box_le_smoothed_norm hD₀ hC u v Rphys Clo Ns Hs K W base J hbase hJ
      β τ x y scale hRphys _ hK hW
    intro c hc
    exact ⟨(hCphys c (mem_filter.mp hc).1).1, (mem_filter.mp hc).2⟩
  · apply sharedShortSquaredKernelSource_box_le_smoothed_norm hD₀ (by positivity : 0 < 2 * C) u v Rphys Chi Ns Hs K W
      base J hbase hJ β τ x y scale hRphys _ hK hW
    intro c hc
    have hhi := (hCphys c (mem_filter.mp hc).1).2
    have hlo := (mem_filter.mp hc).2
    constructor <;> linarith

end
end Erdos287.PairPrimeMoment
