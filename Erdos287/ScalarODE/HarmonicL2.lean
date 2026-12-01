module

public import Erdos287.ScalarODE
public import Erdos287.MaassPoincare.FourierODE.Growth
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A square-integrable positive-frequency harmonic solution on a half-line vanishes. -/

@[expose] public section

namespace Erdos287.ScalarODE

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma local_norm_integral_square_le {g : ℝ → ℂ} {y : ℝ}
    (hg : ContinuousOn g (Icc y (y + 3))) :
    (∫ t in y..y + 3, ‖g t‖) ^ 2 ≤ 3 * ∫ t in y..y + 3, ‖g t‖ ^ 2 := by
  let J : ℝ := ∫ t in y..y + 3, ‖g t‖
  have hI : IntervalIntegrable (fun t => ‖g t‖) volume y (y + 3) :=
    hg.norm.intervalIntegrable_of_Icc (by linarith : y ≤ y + 3)
  have hI2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume y (y + 3) :=
    (hg.norm.pow 2).intervalIntegrable_of_Icc (by linarith : y ≤ y + 3)
  have hnonneg : 0 ≤ ∫ t in y..y + 3, (‖g t‖ - J / 3) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have heq : (fun t => (‖g t‖ - J / 3) ^ 2) =
      fun t => (‖g t‖ ^ 2 - (2 * J / 3) * ‖g t‖) + J ^ 2 / 9 := by
    funext t
    ring
  rw [heq, intervalIntegral.integral_add (hI2.sub (hI.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hI2 (hI.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnonneg
  change 0 ≤ (∫ t in y..y + 3, ‖g t‖ ^ 2) - (2 * J / 3) * J + (y + 3 - y) * (J ^ 2 / 9) at hnonneg
  change J ^ 2 ≤ _
  nlinarith

def harmonicEnergy (k : ℝ) (g : ℝ → ℂ) (y : ℝ) : ℝ :=
  ‖deriv g y‖ ^ 2 + k ^ 2 * ‖g y‖ ^ 2

lemma harmonicEnergy_constant {g : ℝ → ℂ} {k : ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioi (0 : ℝ)))
    (hODE : ∀ y, 0 < y → deriv (deriv g) y = (-k ^ 2 : ℝ) • g y) :
    ∃ E : ℝ, ∀ y, 0 < y → harmonicEnergy k g y = E := by
  have hgp : ContDiffOn ℝ 1 (deriv g) (Ioi (0 : ℝ)) := hg.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : HasDerivAt (harmonicEnergy k g) 0 y := by
    have h0 := ((hg.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have h1 := ((hgp.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    rw [hODE y hy] at h1
    convert! h1.norm_sq.add (h0.norm_sq.const_mul (k ^ 2)) using 1
    simp only [inner_smul_right, real_inner_comm]
    ring
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hd y hy).deriv)

theorem harmonic_L2_eq_zero {g : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (hg : ContDiffOn ℝ 2 g (Ioi (0 : ℝ)))
    (hODE : ∀ y, 0 < y → deriv (deriv g) y = (-k ^ 2 : ℝ) • g y)
    (hL2 : IntegrableOn (fun y => ‖g y‖ ^ 2) (Ici (0 : ℝ))) :
    ∀ y, 0 < y → g y = 0 := by
  obtain ⟨E, hE⟩ := harmonicEnergy_constant hg hODE
  let C : ℝ := 5 + 7 * k ^ 2
  let D : ℝ := 3 * (1 + k ^ 2) * C ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound (y : ℝ) (hy : 1 ≤ y) : E ≤ D * (∫ t in Ici y, ‖g t‖ ^ 2) := by
    have hy0 : 0 < y := by linarith
    have hlocal := MaassPoincare.ode_local_cauchy_bound hg hy0 (sq_nonneg k) (fun t ht => by
      rw [hODE t (hy0.trans_le ht.1), norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg k)])
    have hsq := local_norm_integral_square_le
      (hg.continuousOn.mono (fun t ht => hy0.trans_le ht.1))
    have hJ : 0 ≤ ∫ t in y..y + 3, ‖g t‖ :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
    have hdata := pow_le_pow_left₀ (add_nonneg (norm_nonneg (g y)) (norm_nonneg (deriv g y))) hlocal 2
    have htail : (∫ t in y..y + 3, ‖g t‖ ^ 2) ≤ ∫ t in Ici y, ‖g t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : y ≤ y + 3)]
      exact setIntegral_mono_set (hL2.mono_set (Ici_subset_Ici.mpr (by linarith)))
        (ae_of_all _ (fun _ => sq_nonneg _))
        (show Ioc y (y + 3) ⊆ Ici y from fun _ ht => ht.1.le).eventuallySubset
    have hval : ‖g y‖ ^ 2 ≤ (‖g y‖ + ‖deriv g y‖) ^ 2 := by nlinarith [norm_nonneg (g y), norm_nonneg (deriv g y)]
    have hder : ‖deriv g y‖ ^ 2 ≤ (‖g y‖ + ‖deriv g y‖) ^ 2 := by nlinarith [norm_nonneg (g y), norm_nonneg (deriv g y)]
    rw [← hE y hy0]
    calc
      _ ≤ (1 + k ^ 2) * (‖g y‖ + ‖deriv g y‖) ^ 2 := by
        dsimp only [harmonicEnergy]
        have hh := mul_le_mul_of_nonneg_left hval (sq_nonneg k)
        nlinarith only [hh, hder]
      _ ≤ (1 + k ^ 2) * (C ^ 2 * (∫ t in y..y + 3, ‖g t‖) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [C, mul_pow] using hdata
      _ ≤ (1 + k ^ 2) * (C ^ 2 * (3 * ∫ t in Ici y, ‖g t‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left htail (by norm_num))) (sq_nonneg C)
      _ = _ := by dsimp [D]; ring
  have ht : Tendsto (fun y : ℝ => D * ∫ t in Ici y, ‖g t‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using (tendsto_integral_Ici_zero (f := fun t => ‖g t‖ ^ 2) tendsto_id).const_mul D
  have hE0 : E ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact hbound y hy)
  intro y hy
  have hh := hE y hy
  have hnonneg : 0 ≤ harmonicEnergy k g y := by dsimp [harmonicEnergy]; positivity
  have hz : k ^ 2 * ‖g y‖ ^ 2 = 0 := by
    dsimp [harmonicEnergy] at hh
    nlinarith [sq_nonneg ‖deriv g y‖, sq_nonneg ‖g y‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hk.ne')))

end

end Erdos287.ScalarODE
