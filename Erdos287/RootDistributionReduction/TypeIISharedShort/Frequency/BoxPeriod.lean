import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WFSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedAuxiliaryRoots preSieveModulus preSieveCutoff actualDensityResidue

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualShared_boxed_period_le
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    {Qcap Rcap Scap : ℝ} (hQ0 : 0 ≤ Qcap) (hR0 : 0 ≤ Rcap) (hS0 : 0 ≤ Scap)
    (hQ : ∀ q ∈ S, (q : ℝ) ≤ Qcap) (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ Rcap)
    (hs : (short : ℝ) ≤ Scap) (i z : ActualDensityRoot A e N S T short)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0)
    (hz : actualPairCarrierRootWeight P hN f z ≠ 0) :
    (Nat.lcm (actualDensityModulus i) (actualDensityModulus z) : ℝ) ≤
      (zeroModeFixedModulus A (e (.inl 0)) : ℝ) * Scap * Qcap ^ 2 * Rcap ^ 2 := by
  let F := zeroModeFixedModulus A (e (.inl 0))
  have he (v : ActualDensityRoot A e N S T short) :
      actualDensityModulus v = (F * short) * actualSharedComposite v := by
    dsimp only [actualDensityModulus, actualSharedComposite, F, zeroModeFixedModulus]
    ring
  have hqr (v : ActualDensityRoot A e N S T short)
      (hv : actualPairCarrierRootWeight P hN f v ≠ 0) :
      (actualSharedComposite v : ℝ) ≤ Qcap * Rcap := by
    have hq := hQ v.1.val.1 (mem_product.mp (mem_filter.mp v.1.property).1).1
    have hr := hf v.1.val.2 (actualSharedWeight_main_nonzero hN f v
      (actualSharedPairWeight_density_ne_zero P hN f v hv))
    change ((v.1.val.1 * v.1.val.2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul hq hr (Nat.cast_nonneg _) hQ0
  have hl := Nat.le_of_dvd
    (Nat.mul_pos (actualSharedComposite_pos i) (actualSharedComposite_pos z))
    (Nat.lcm_dvd_mul (actualSharedComposite i) (actualSharedComposite z))
  rw [he i, he z, Nat.lcm_mul_left, Nat.cast_mul]
  calc
    _ ≤ ((F * short : ℕ) : ℝ) * ((actualSharedComposite i : ℝ) * (actualSharedComposite z : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Nat.cast_nonneg _)
    _ ≤ ((F : ℝ) * Scap) * ((Qcap * Rcap) * (Qcap * Rcap)) :=
      mul_le_mul (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg F))
        (mul_le_mul (hqr i hi) (hqr z hz) (Nat.cast_nonneg _) (mul_nonneg hQ0 hR0))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg F) hS0)
    _ = _ := by dsimp only [F]; ring

end
end Erdos287.PairPrimeMoment
