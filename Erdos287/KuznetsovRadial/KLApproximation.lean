import Erdos287.KuznetsovRadial.KOneMass

/-! Actual approximate-identity convergence for the native K₁ Abel kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def klRescaledDenominator (a z : ℝ) : ℝ := z ^ 2 + 1 + a * z

def klRescaledIntegrand (f : ℝ → ℂ) (x a z : ℝ) : ℂ :=
  (1 / klRescaledDenominator a z : ℝ) •
    (kOneMass (|x * a| * Real.sqrt (klRescaledDenominator a z)) • f (x * (1 + a * z)))

theorem klRescaledDenominator_lower {a : ℝ} (ha : |a| ≤ 1) (z : ℝ) :
    (1 + z ^ 2) / 2 ≤ klRescaledDenominator a z := by
  have hp : -|z| ≤ a * z := by
    have h := neg_le_abs (a * z)
    rw [abs_mul] at h
    have h' := mul_le_mul_of_nonneg_right ha (abs_nonneg z)
    nlinarith
  unfold klRescaledDenominator
  nlinarith [sq_nonneg (|z| - 1), sq_abs z]

theorem klRescaledDenominator_pos {a : ℝ} (ha : |a| ≤ 1) (z : ℝ) :
    0 < klRescaledDenominator a z := by
  have h := klRescaledDenominator_lower ha z
  nlinarith [sq_nonneg z]

theorem norm_klRescaledIntegrand_le {f : ℝ → ℂ} {C x a : ℝ}
    (hC : 0 ≤ C) (hf : ∀ y, ‖f y‖ ≤ C) (ha : |a| ≤ 1) (z : ℝ) :
    ‖klRescaledIntegrand f x a z‖ ≤ (2 * C) * (1 + z ^ 2)⁻¹ := by
  have hd := klRescaledDenominator_pos ha z
  have hmass0 := kOneMass_nonnegative (|x * a| * Real.sqrt (klRescaledDenominator a z))
  have hmass1 := kOneMass_le_one (|x * a| * Real.sqrt (klRescaledDenominator a z))
  rw [klRescaledIntegrand, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hd), abs_of_nonneg hmass0]
  calc
    _ ≤ (1 / klRescaledDenominator a z) * (1 * C) := by gcongr; exact hf _
    _ ≤ _ := by
      have hh := klRescaledDenominator_lower ha z
      have hi : 1 / klRescaledDenominator a z ≤ 2 * (1 + z ^ 2)⁻¹ := by
        calc
          _ ≤ 1 / ((1 + z ^ 2) / 2) := one_div_le_one_div_of_le (by positivity) hh
          _ = _ := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hi hC]

theorem klRescaledIntegrand_measurable {f : ℝ → ℂ} (hf : Continuous f) (x a : ℝ) :
    AEStronglyMeasurable (klRescaledIntegrand f x a) volume := by
  have hmass := continuous_kOneMass.measurable
  have hfm := hf.measurable
  apply Measurable.aestronglyMeasurable
  unfold klRescaledIntegrand klRescaledDenominator
  fun_prop

theorem klRescaledIntegrand_tendsto {f : ℝ → ℂ} (hf : Continuous f) (x z : ℝ) :
    Tendsto (fun a : ℝ => klRescaledIntegrand f x a z) (𝓝 0)
      (𝓝 ((1 / (1 + z ^ 2) : ℝ) • f x)) := by
  have hmass := continuous_kOneMass
  have hc : ContinuousAt (fun a : ℝ => klRescaledIntegrand f x a z) 0 := by
    unfold klRescaledIntegrand klRescaledDenominator
    have h0den : 0 < z ^ 2 + 1 + (0 : ℝ) * z := by
      simp only [zero_mul, add_zero]
      positivity
    fun_prop (disch := exact h0den.ne')
  convert! hc.tendsto using 1
  simp only [klRescaledIntegrand, klRescaledDenominator, mul_zero, zero_mul, add_zero,
    abs_zero, kOneMass_zero, mul_one, one_smul]
  congr 1
  ring

/-- The actual K₁ Abel kernel tends to the identity for every bounded continuous function,
after the exact local physical change of variables. -/
theorem klRescaled_integral_tendsto {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ y, ‖f y‖ ≤ C) (x : ℝ) :
    Tendsto (fun a : ℝ => (1 / Real.pi : ℝ) •
      ∫ z : ℝ, klRescaledIntegrand f x a z) (𝓝 0) (𝓝 (f x)) := by
  have ha : ∀ᶠ a : ℝ in 𝓝 0, |a| ≤ 1 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with a ha
    exact abs_le.mpr ha
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ => (2 * C) * (1 + z ^ 2)⁻¹)
    (Eventually.of_forall (fun a => klRescaledIntegrand_measurable hf x a))
    (by
      filter_upwards [ha] with a ha
      exact Eventually.of_forall (norm_klRescaledIntegrand_le hC hbound ha))
    (integrable_inv_one_add_sq.const_mul (2 * C))
    (Eventually.of_forall (klRescaledIntegrand_tendsto hf x))
  have htarget : (∫ z : ℝ, (1 / (1 + z ^ 2) : ℝ) • f x) = Real.pi • f x := by
    rw [integral_smul_const]
    simpa only [one_div] using congrArg (fun r : ℝ => r • f x) integral_univ_inv_one_add_sq
  rw [htarget] at hi
  have h := hi.const_smul (1 / Real.pi : ℝ)
  simpa only [smul_smul, one_div, inv_mul_cancel₀ Real.pi_ne_zero, one_smul] using h

def klAbelDenominator (x a y : ℝ) : ℝ := (x - y) ^ 2 + x * y * a ^ 2

def klAbelPhysicalIntegrand (f : ℝ → ℂ) (x a y : ℝ) : ℂ :=
  (x * a / klAbelDenominator x a y : ℝ) •
    (kOneMass (Real.sqrt (klAbelDenominator x a y)) • f y)

/-- The genuine positive-height Abel kernel, normalized by `dy/π`. -/
def klAbelPhysicalIntegral (f : ℝ → ℂ) (x a : ℝ) : ℂ :=
  (1 / Real.pi : ℝ) • ∫ y in Ioi (0 : ℝ), klAbelPhysicalIntegrand f x a y

lemma klAbelDenominator_rescale (x a z : ℝ) :
    klAbelDenominator x a (x * (1 + a * z)) =
      (x * a) ^ 2 * klRescaledDenominator a z := by
  unfold klAbelDenominator klRescaledDenominator
  ring

lemma klAbelPhysicalIntegrand_rescale {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (ha1 : |a| ≤ 1)
    (f : ℝ → ℂ) (z : ℝ) :
    (x * a) • klAbelPhysicalIntegrand f x a (x + (x * a) * z) =
      klRescaledIntegrand f x a z := by
  have hd := klRescaledDenominator_pos ha1 z
  have hxa := mul_pos hx ha
  rw [show x + (x * a) * z = x * (1 + a * z) by ring]
  unfold klAbelPhysicalIntegrand klRescaledIntegrand
  rw [klAbelDenominator_rescale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, smul_smul]
  congr 1
  field_simp

theorem klAbelPhysicalIntegral_eq_rescaled {f : ℝ → ℂ}
    (hpositive : ∀ y ≤ 0, f y = 0) {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (ha1 : |a| ≤ 1) :
    klAbelPhysicalIntegral f x a =
      (1 / Real.pi : ℝ) • ∫ z : ℝ, klRescaledIntegrand f x a z := by
  let H := klAbelPhysicalIntegrand f x a
  have hxa := mul_pos hx ha
  have hIoi : (∫ y in Ioi (0 : ℝ), H y) = ∫ y : ℝ, H y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hy0 : y ≤ 0 := le_of_not_gt hy
    simp only [H, klAbelPhysicalIntegrand, hpositive y hy0, smul_zero]
  have hscale : (∫ y : ℝ, H y) = (x * a) • ∫ z : ℝ, H (x + (x * a) * z) := by
    have hs := congrArg (fun w : ℂ => (x * a) • w)
      (Measure.integral_comp_mul_left (fun v : ℝ => H (x + v)) (x * a))
    rw [integral_add_left_eq_self, smul_smul, abs_of_pos (inv_pos.mpr hxa),
      mul_inv_cancel₀ hxa.ne', one_smul] at hs
    exact hs.symm
  change (1 / Real.pi : ℝ) • (∫ y in Ioi (0 : ℝ), H y) = _
  rw [hIoi, hscale, ← integral_smul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (klAbelPhysicalIntegrand_rescale hx ha ha1 f)

/-- The actual native K₁ Abel operator converges to the identity on positive heights. -/
theorem klAbelPhysicalIntegral_tendsto {f : ℝ → ℂ} (hf : Continuous f)
    (hpositive : ∀ y ≤ 0, f y = 0) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ y, ‖f y‖ ≤ C)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (klAbelPhysicalIntegral f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hi : Tendsto (fun a : ℝ => (1 / Real.pi : ℝ) • ∫ z : ℝ, klRescaledIntegrand f x a z)
      (𝓝[>] 0) (𝓝 (f x)) :=
    (klRescaled_integral_tendsto hf hC hbound x).mono_left nhdsWithin_le_nhds
  apply hi.congr'
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, |a| ≤ 1 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with a ha
    exact abs_le.mpr ha
  filter_upwards [ha, self_mem_nhdsWithin] with a ha ha0
  exact (klAbelPhysicalIntegral_eq_rescaled hpositive hx ha0 ha).symm

end

end Erdos287.KuznetsovRadial
