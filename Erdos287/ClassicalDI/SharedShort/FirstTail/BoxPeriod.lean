import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport

namespace Erdos287.ClassicalDI.SharedShort

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedAuxiliaryRoots preSieveModulus preSieveCutoff Dispersion.actualDensityResidue

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actual_boxed_period_le
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    {Qcap Rcap Scap : ℝ} (hQ0 : 0 ≤ Qcap) (hR0 : 0 ≤ Rcap) (hS0 : 0 ≤ Scap)
    (hQ : ∀ q ∈ S, (q : ℝ) ≤ Qcap) (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ Rcap)
    (hs : (short : ℝ) ≤ Scap) (i z : Dispersion.ActualDensityRoot A e N S T short)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0)
    (hz : actualPairCarrierRootWeight P hN f z ≠ 0) :
    (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ) ≤
      (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * Scap * Qcap ^ 2 * Rcap ^ 2 := by
  let F := Dispersion.zeroModeFixedModulus A (e (.inl 0))
  have he (v : Dispersion.ActualDensityRoot A e N S T short) :
      Dispersion.actualDensityModulus v = (F * short) * Native.actualSharedComposite v := by
    dsimp only [Dispersion.actualDensityModulus, Native.actualSharedComposite, F, Dispersion.zeroModeFixedModulus]
    ring
  have hqr (v : Dispersion.ActualDensityRoot A e N S T short)
      (hv : actualPairCarrierRootWeight P hN f v ≠ 0) :
      (Native.actualSharedComposite v : ℝ) ≤ Qcap * Rcap := by
    have hq := hQ v.1.val.1 (mem_product.mp (mem_filter.mp v.1.property).1).1
    have hr := hf v.1.val.2 (Native.actualSharedWeight_main_nonzero hN f v
      (Native.actualSharedPairWeight_density_ne_zero P hN f v hv))
    change ((v.1.val.1 * v.1.val.2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul hq hr (Nat.cast_nonneg _) hQ0
  have hl := Nat.le_of_dvd
    (Nat.mul_pos (Native.actualSharedComposite_pos i) (Native.actualSharedComposite_pos z))
    (Nat.lcm_dvd_mul (Native.actualSharedComposite i) (Native.actualSharedComposite z))
  rw [he i, he z, Nat.lcm_mul_left, Nat.cast_mul]
  calc
    _ ≤ ((F * short : ℕ) : ℝ) * ((Native.actualSharedComposite i : ℝ) * (Native.actualSharedComposite z : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Nat.cast_nonneg _)
    _ ≤ ((F : ℝ) * Scap) * ((Qcap * Rcap) * (Qcap * Rcap)) :=
      mul_le_mul (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg F))
        (mul_le_mul (hqr i hi) (hqr z hz) (Nat.cast_nonneg _) (mul_nonneg hQ0 hR0))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg F) hS0)
    _ = _ := by dsimp only [F]; ring

end
end Erdos287.ClassicalDI.SharedShort
