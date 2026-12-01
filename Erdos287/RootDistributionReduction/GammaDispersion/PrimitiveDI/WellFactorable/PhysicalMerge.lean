import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassSquare

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortSquaredKernelSource_re_nonneg (c v : ℕ+) (u r : ℕ)
    (N H : Finset ℕ) (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) :
    0 ≤ (sharedShortSquaredKernelSource c v u r N H (base * J) J β τ z y scale).re := by
  rw [sharedShortSquaredKernelSource_eq_class_squares c v u r N H base J hbase hJ β τ z y scale,
    Complex.ofReal_re]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem primitiveProduct_nonnegative_sum_le (P : Finset (ℕ × ℕ)) (C : Finset ℕ)
    (F : ℕ → ℝ) (T : ℝ) (hF : ∀ c ∈ C, 0 ≤ F c)
    (hmap : ∀ p ∈ P, p.1 * p.2 ∈ C) (hC : ∀ c ∈ C, c ≠ 0)
    (hdiv : ∀ c ∈ C, (c.divisors.card : ℝ) ≤ T) :
    (∑ p ∈ P, F (p.1 * p.2)) ≤ T * ∑ c ∈ C, F c := by
  rw [← sum_fiberwise_of_maps_to hmap (fun p : ℕ × ℕ ↦ F (p.1 * p.2)), mul_sum]
  apply sum_le_sum
  intro c hc
  calc
    _ = ((primitiveProductFibre P c).card : ℝ) * F c := by
      simp only [primitiveProductFibre]
      trans ∑ _p ∈ P.filter (fun p : ℕ × ℕ ↦ p.1 * p.2 = c), F c
      · apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      · simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (primitiveProductFibre_card_le P c (hC c hc))).trans (hdiv c hc)) (hF c hc)

def sharedShortPhysicalKernelSource (v : ℕ+) (u r : ℕ) (N H : Finset ℕ) (base J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (c : ℕ) : ℝ :=
  if hc : 0 < c then
    (sharedShortSquaredKernelSource ⟨c, hc⟩ v u r N H (base * J) J β τ z y scale).re
  else 0

theorem sharedShortPhysicalKernelSource_nonneg (v : ℕ+) (u r : ℕ) (N H : Finset ℕ)
    (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (c : ℕ) :
    0 ≤ sharedShortPhysicalKernelSource v u r N H base J β τ z y scale c := by
  unfold sharedShortPhysicalKernelSource
  split_ifs with hc
  · exact sharedShortSquaredKernelSource_re_nonneg ⟨c, hc⟩ v u r N H base J hbase hJ β τ z y scale
  · rfl

theorem sharedShortPhysicalKernelSource_product_merge (v : ℕ+) (u : ℕ)
    (R : Finset ℕ) (P : Finset (ℕ × ℕ)) (C : Finset ℕ) (N H : Finset ℕ)
    (base J : ℕ) (hbase : 0 < base) (hJ : 0 < J) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ)
    (T : ℝ) (hmap : ∀ p ∈ P, p.1 * p.2 ∈ C) (hC : ∀ c ∈ C, c ≠ 0)
    (hdiv : ∀ c ∈ C, (c.divisors.card : ℝ) ≤ T) :
    (∑ r ∈ R, ∑ p ∈ P,
      sharedShortPhysicalKernelSource v u r N H base J β τ z y scale (p.1 * p.2)) ≤
      T * ∑ r ∈ R, ∑ c ∈ C, sharedShortPhysicalKernelSource v u r N H base J β τ z y scale c := by
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  exact primitiveProduct_nonnegative_sum_le P C _ T
    (fun c hc ↦ sharedShortPhysicalKernelSource_nonneg v u r N H base J hbase hJ β τ z y scale c)
    hmap hC hdiv

end

end Erdos287.PairPrimeMoment
