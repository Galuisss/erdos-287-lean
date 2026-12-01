/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors, Codex

Adapted from TauCeti at eae3d0281f10c1d28b98a69ddeecec5e0144efb2:
Analysis/Calculus/RealCharts, SpecialFunctions/Beta/Substitution,
and SpecialFunctions/Gamma/MellinBarnes/Basic.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Algebra.Order.Group.Pointwise.Interval

@[expose] public section

noncomputable section

namespace Erdos287.TauCetiPort.Beta

open Set MeasureTheory Complex

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-! ### The chart `u ↦ u / (1 - u)` -/

/-- The chart `u ↦ u / (1 - u)` is strictly increasing on `(-∞, 1)`. -/
lemma strictMonoOn_div_one_sub : StrictMonoOn (fun u : α => u / (1 - u)) (Iio 1) := by
  intro u hu v hv huv
  rw [div_lt_div_iff₀ (sub_pos.2 hu) (sub_pos.2 hv)]
  nlinarith

/-- The chart `u ↦ u / (1 - u)` carries `(u₀, 1)` onto `(u₀ / (1 - u₀), ∞)` for `u₀ < 1`. -/
lemma image_div_one_sub_Ioo {u0 : α} (hu1 : u0 < 1) :
    (fun u : α => u / (1 - u)) '' Ioo u0 1 = Ioi (u0 / (1 - u0)) := by
  have heq : EqOn (fun u : α => u / (1 - u)) ((· - 1) ∘ (·⁻¹) ∘ (1 - ·)) (Ioo u0 1) :=
    fun u hu => by
      have : (1 : α) - u ≠ 0 := (sub_pos.2 hu.2).ne'
      simp only [Function.comp_apply]
      field_simp
      ring
  have h0 : (0 : α) < 1 - u0 := sub_pos.2 hu1
  rw [heq.image_eq, image_comp, image_comp, image_const_sub_Ioo, sub_self, image_inv_eq_inv,
    inv_Ioo_0_left h0, image_sub_const_Ioi]
  congr 1
  field_simp
  ring

/-- The derivative of the chart `u ↦ u / (1 - u)` is `(1 - u) ^ (-2)`. -/
lemma hasDerivAt_div_one_sub {u : 𝕜} (hu : u ≠ 1) :
    HasDerivAt (fun t : 𝕜 => t / (1 - t)) ((1 - u) ^ 2)⁻¹ u :=
  ((hasDerivAt_id' u).div ((hasDerivAt_id' u).const_sub 1)
    (sub_ne_zero.2 hu.symm)).congr_deriv (by ring)

/-- The substitution `v = u / (1 - u)` identifies integration over the ray starting at
`ρ / (1 - ρ)` with integration over `(ρ, 1)`, including totalized integrals without convergence
hypotheses. The positive Jacobian is `(1 - u)⁻²`. -/
theorem integral_Ioi_eq_integral_div_one_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) {ρ : ℝ} (hρ : ρ < 1) :
    ∫ v in Ioi (ρ / (1 - ρ)), f v =
      ∫ u in Ioo ρ 1, ((1 - u) ^ 2)⁻¹ • f (u / (1 - u)) := by
  rw [← image_div_one_sub_Ioo hρ]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_div_one_sub hu.2.ne).hasDerivWithinAt)
    (strictMonoOn_div_one_sub.monotoneOn.mono Ioo_subset_Iio_self) f

/-- Absolute integrability is preserved by the substitution `v = u / (1 - u)` from `(ρ, 1)`
onto the ray starting at `ρ / (1 - ρ)`, with its Jacobian included in the pulled-back function. -/
theorem integrableOn_Ioi_iff_integrableOn_div_one_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) {ρ : ℝ} (hρ : ρ < 1) :
    IntegrableOn f (Ioi (ρ / (1 - ρ))) ↔
      IntegrableOn (fun u ↦ ((1 - u) ^ 2)⁻¹ • f (u / (1 - u))) (Ioo ρ 1) := by
  rw [← image_div_one_sub_Ioo hρ]
  exact integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_div_one_sub hu.2.ne).hasDerivWithinAt)
    (strictMonoOn_div_one_sub.monotoneOn.mono Ioo_subset_Iio_self) f


/-- Under the chart `u ↦ u / (1 - u)` for `u < 1`, the Mellin integrand of
`(1 + t)^{-a}` at `s`, including the positive Jacobian, becomes the beta weight with
parameters `s` and `a - s`. -/
theorem inv_sq_smul_div_cpow_smul_one_add_cpow (s a : ℂ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u < 1) :
    ((1 - u) ^ 2)⁻¹ •
        (((u / (1 - u) : ℝ) : ℂ) ^ (s - 1) *
          (1 + ((u / (1 - u) : ℝ) : ℂ)) ^ (-a)) =
      (u : ℂ) ^ (s - 1) * (1 - (u : ℂ)) ^ (a - s - 1) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  have hd : ((1 - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1u.ne'
  have hbase : 1 + ((u / (1 - u) : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ)⁻¹ := by
    have hd' : (1 : ℂ) - (u : ℂ) ≠ 0 := by exact_mod_cast h1u.ne'
    push_cast
    field_simp [hd']
    <;> ring
  have hsq : (((1 - u : ℝ) : ℂ) ^ 2)⁻¹ = ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) := by
    rw [cpow_neg, cpow_two]
  have hdiv : ((u / (1 - u) : ℝ) : ℂ) ^ (s - 1) =
      (u : ℂ) ^ (s - 1) * ((1 - u : ℝ) : ℂ) ^ (-(s - 1)) := by
    rw [ofReal_div, div_eq_mul_inv, ← ofReal_inv,
      mul_cpow_ofReal_nonneg hu0 (inv_nonneg.mpr h1u.le), ofReal_inv,
      inv_cpow_ofReal_nonneg h1u.le, ← cpow_neg]
  rw [real_smul, hbase, ofReal_inv, ofReal_pow, hdiv,
    inv_cpow_ofReal_nonneg h1u.le, hsq, ← cpow_neg, neg_neg]
  calc
    _ = (u : ℂ) ^ (s - 1) *
        (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) * ((1 - u : ℝ) : ℂ) ^ (-(s - 1)) *
          ((1 - u : ℝ) : ℂ) ^ a) := by ring
    _ = _ := by
      rw [← cpow_add _ _ hd, ← cpow_add _ _ hd]
      congr 2
      · push_cast
        ring
      · ring


/-- Euler's second beta integral, with its actual absolute convergence. -/
theorem secondBeta {s a : ℂ} (hs : 0 < s.re) (hsa : s.re < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-a)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-a)) =
        Gamma s * Gamma (a - s) / Gamma a := by
  have has : 0 < (a - s).re := by simpa using hsa
  have hbeta : IntegrableOn (fun u : ℝ =>
      (u : ℂ) ^ (s - 1) * (1 - (u : ℂ)) ^ (a - s - 1)) (Ioo 0 1) := by
    have h := betaIntegral_convergent hs has
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.mono_set Ioo_subset_Ioc_self
  have hchart := integrableOn_Ioi_iff_integrableOn_div_one_sub
    (fun t : ℝ => (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-a))
    (ρ := 0) zero_lt_one
  constructor
  · simpa only [zero_div] using hchart.mpr (hbeta.congr_fun
      (fun u hu => (inv_sq_smul_div_cpow_smul_one_add_cpow s a hu.1.le hu.2).symm)
      measurableSet_Ioo)
  · have heq := integral_Ioi_eq_integral_div_one_sub
      (fun t : ℝ => (t : ℂ) ^ (s - 1) * (1 + (t : ℂ)) ^ (-a))
      (ρ := 0) zero_lt_one
    simp only [zero_div] at heq
    rw [heq, setIntegral_congr_fun measurableSet_Ioo
      (fun u hu => inv_sq_smul_div_cpow_smul_one_add_cpow s a hu.1.le hu.2),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← betaIntegral, betaIntegral_eq_Gamma_mul_div _ _ hs has, add_sub_cancel]

end Erdos287.TauCetiPort.Beta
