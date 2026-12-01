/-
Adapted from lixiang90/chen_theorem, commit 11dcca8fc3ab340358503278c46d72aef072a6e7.
Apache-2.0; see LICENSE and NOTICE in this directory.
-/
import Erdos287.LinearSieve.BuchstabParameter

open Finset MeasureTheory
open scoped Classical

namespace Erdos287.LinearSieve

theorem primeDensity_real_ratio_le_generic (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) {w z : ℝ}
    (hw : 2 ≤ w) (hwz : w ≤ z) (hlog : 160 ≤ Real.log (⌊w⌋₊ : ℝ)) :
    sieveProduct P primeDensity (⌊w⌋₊ + 1) / sieveProduct P primeDensity (⌊z⌋₊ + 1) ≤
      (1 + 2048 / Real.log w) * (Real.log z / Real.log w) := by
  have hb := primeDensity_real_ratio_le_explicit P hP hodd hw hwz hlog
  have hκ : 6 * 176 + 2 * Real.log 2 ≤ (2048 : ℝ) := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right hκ (Real.log_nonneg (by linarith))))
    (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))))

theorem weighted_buchstab_bound_generic (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (w : ℝ) (z : ℕ)
    (hw2 : 2 ≤ w) (hlog : 160 ≤ Real.log (⌊w⌋₊ : ℝ)) (hwz : w ≤ z) (f : ℝ → ℝ)
    (hfd : ∀ t ∈ Set.Icc w (z : ℝ), DifferentiableAt ℝ f t)
    (hfi : IntegrableOn (deriv f) (Set.Icc w (z : ℝ))) (hfw : 0 ≤ f w)
    (hfderiv : ∀ t ∈ Set.Icc w (z : ℝ), 0 ≤ deriv f t) :
    (∑ p ∈ Ioc ⌊w⌋₊ z, f p * buchstabCoefficient P z p) ≤
      f w * buchstabTailMajorant 2048 z w +
        ∫ t in Set.Ioc w (z : ℝ), deriv f t * buchstabTailMajorant 2048 z t := by
  have htail : ∀ t ∈ Set.Icc w (z : ℝ),
      coefficientTail (buchstabCoefficient P z) z t ≤ buchstabTailMajorant 2048 z t := by
    intro t ht
    rw [coefficientTail_buchstab P hP hodd]
    have hb := primeDensity_real_ratio_le_generic P hP hodd (hw2.trans ht.1) ht.2 (hlog.trans (Real.log_le_log (by have hl := Real.log_le_self (Nat.cast_nonneg ⌊w⌋₊); linarith) (by exact_mod_cast Nat.floor_mono ht.1)))
    simpa only [Nat.floor_natCast, buchstabTailMajorant] using sub_le_sub_right hb 1
  have hMi := hfi.mul_continuousOn (continuousOn_buchstabTailMajorant 2048 w z hw2) isCompact_Icc
  simpa only [Nat.floor_natCast] using
    sum_mul_le_coefficientTail_majorant (buchstabCoefficient P z) w z (by linarith) hwz
      f (buchstabTailMajorant 2048 z) hfd hfi hfw hfderiv htail hMi


theorem weighted_buchstab_density_bound_generic (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (w : ℝ) (z : ℕ)
    (hw2 : 2 ≤ w) (hlog : 160 ≤ Real.log (⌊w⌋₊ : ℝ)) (hwz : w ≤ z) (f : ℝ → ℝ)
    (hfd : ∀ t ∈ Set.Icc w (z : ℝ), DifferentiableAt ℝ f t)
    (hfi : IntegrableOn (deriv f) (Set.Icc w (z : ℝ))) (hfw : 0 ≤ f w)
    (hfderiv : ∀ t ∈ Set.Icc w (z : ℝ), 0 ≤ deriv f t) :
    (∑ p ∈ Ioc ⌊w⌋₊ z, f p * buchstabCoefficient P z p) ≤
      2048 * f z / Real.log z +
        ∫ t in Set.Ioc w (z : ℝ), f t * buchstabDensityMajorant 2048 z t := by
  have hb := weighted_buchstab_bound_generic P hP hodd w z hw2 hlog hwz f hfd hfi hfw hfderiv
  rwa [buchstabTailMajorant_integral_eq 2048 w z hw2 hwz f hfd hfi] at hb


theorem weighted_buchstab_partial_summation_generic (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (w : ℝ) (z : ℕ)
    (hw2 : 2 ≤ w) (hlog : 160 ≤ Real.log (⌊w⌋₊ : ℝ)) (hwz : w ≤ z) (f : ℝ → ℝ)
    (hfd : ∀ t ∈ Set.Icc w (z : ℝ), DifferentiableAt ℝ f t)
    (hfi : IntegrableOn (deriv f) (Set.Icc w (z : ℝ)))
    (hf : ∀ t ∈ Set.Icc w (z : ℝ), 0 ≤ f t)
    (hfderiv : ∀ t ∈ Set.Icc w (z : ℝ), 0 ≤ deriv f t)
    (hscale : ∀ t ∈ Set.Icc w (z : ℝ), f t * Real.log z ≤ f z * Real.log t) :
    (∑ p ∈ Ioc ⌊w⌋₊ z, f p * buchstabCoefficient P z p) ≤
      Real.log z * (∫ t in Set.Ioc w (z : ℝ), f t * logSieveKernel t) +
        4096 * f z / Real.log w := by
  have hb := weighted_buchstab_density_bound_generic P hP hodd w z hw2 hlog hwz f hfd hfi
    (hf w ⟨le_rfl, hwz⟩) hfderiv
  have he := buchstab_density_error_le 2048 w z (by norm_num) hw2 hwz f
    (fun t ht => (hfd t ht).continuousAt.continuousWithinAt) (hf z ⟨hwz, le_rfl⟩) hscale
  exact hb.trans (by norm_num at he ⊢; exact he)


theorem weighted_buchstab_parameter_bound_generic (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (D w : ℝ) (z : ℕ) (hD : 1 < D)
    (hw2 : 2 ≤ w) (hlog : 160 ≤ Real.log (⌊w⌋₊ : ℝ)) (hwz : w ≤ z) (H : ℝ → ℝ)
    (hHd : ∀ s ∈ Set.Icc (sieveParameter D z) (sieveParameter D w), DifferentiableAt ℝ H s)
    (hHc : ContinuousOn (deriv H) (Set.Icc (sieveParameter D z) (sieveParameter D w)))
    (hH0 : ∀ s ∈ Set.Icc (sieveParameter D z) (sieveParameter D w), 0 ≤ H s)
    (hHderiv : ∀ s ∈ Set.Icc (sieveParameter D z) (sieveParameter D w), deriv H s ≤ 0)
    (hHshape : AntitoneOn (fun s => s * H s)
      (Set.Icc (sieveParameter D z) (sieveParameter D w))) :
    (∑ p ∈ Ioc ⌊w⌋₊ z, H (sieveParameter D p) * buchstabCoefficient P z p) ≤
      (1 / sieveParameter D z) *
        (∫ s in Set.Ioc (sieveParameter D z) (sieveParameter D w), H s) +
          4096 * H (sieveParameter D z) / Real.log w := by
  have hfd : ∀ t ∈ Set.Icc w (z : ℝ),
      DifferentiableAt ℝ (fun t => H (sieveParameter D t)) t := by
    intro t ht
    exact (hasDerivAt_sieveParameter_weight D t (by linarith [ht.1]) H
      (hHd _ (sieveParameter_mem_Icc hD hw2 ht))).differentiableAt
  have hfderiv : ∀ t ∈ Set.Icc w (z : ℝ),
      0 ≤ deriv (fun t => H (sieveParameter D t)) t := by
    intro t ht
    rw [(hasDerivAt_sieveParameter_weight D t (by linarith [ht.1]) H
      (hHd _ (sieveParameter_mem_Icc hD hw2 ht))).deriv]
    apply mul_nonneg_of_nonpos_of_nonpos (hHderiv _ (sieveParameter_mem_Icc hD hw2 ht))
    have hkernel : 0 ≤ logSieveKernel t := by
      have ht0 : 0 < t := by linarith [ht.1]
      unfold logSieveKernel
      positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_pos hD).le) hkernel
  have hb := weighted_buchstab_partial_summation_generic P hP hodd w z hw2 hlog hwz
    (fun t => H (sieveParameter D t)) hfd
    (integrableOn_sieveParameter_weight_deriv D w z hD hw2 H hHd hHc)
    (fun t ht => hH0 _ (sieveParameter_mem_Icc hD hw2 ht)) hfderiv
    (sieveParameter_weight_log_growth D w z hD hw2 hwz H hHshape)
  rwa [integral_sieveParameter_substitution D w z hD hw2 hwz H
    (fun s hs => (hHd s hs).continuousAt.continuousWithinAt)] at hb



end Erdos287.LinearSieve
