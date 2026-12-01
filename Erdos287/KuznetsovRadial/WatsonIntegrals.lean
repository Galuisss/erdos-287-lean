import Erdos287.KuznetsovRadial.WatsonKernel

/-! Absolute convergence and differentiation of the actual oscillatory K kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private lemma abs_sinh_le_cosh (u : ℝ) : |Real.sinh u| ≤ Real.cosh u := by
  have hc := Real.cosh_pos u
  have hs := Real.cosh_sq_sub_sinh_sq u
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Real.cosh u + Real.sinh u),
    sq_nonneg (Real.cosh u - Real.sinh u)]

theorem watson_kernels_uniform_bound (ν : ℂ) {b c M t : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hM : 1 ≤ M) (hct : c ≤ watsonC b t)
    (hC : watsonC b t ≤ M) (hA : watsonA b t ≤ M) (u : ℝ) :
    ‖watsonKernel ν b t u‖ ≤
        (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) * watsonEnvelope c u ∧
    ‖watsonFirstKernel ν b t u‖ ≤
        (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) * watsonEnvelope c u ∧
    ‖watsonSecondKernel ν b t u‖ ≤
        (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) * watsonEnvelope c u := by
  let X := Real.cosh u
  let A := watsonA b t
  let W := watsonArgument b t u
  let B := watsonBoundConstant (2 * ν) c * Real.exp (-(c / 2) * Real.cosh u)
  have hX : 1 ≤ X := Real.one_le_cosh u
  have hA0 : 0 ≤ A := by unfold A watsonA; positivity
  have hW0 : 0 ≤ W := by unfold W watsonArgument watsonC; positivity
  have hW : W ≤ M * X := mul_le_mul_of_nonneg_right hC (Real.cosh_pos u).le
  have hB : 0 ≤ B := mul_nonneg (watsonBoundConstant_pos _ hc).le (Real.exp_pos _).le
  obtain ⟨h0, h1, h2⟩ := nativeK_cosh_uniform_bounds (2 * ν) hc hct u
  change ‖BesselTransform.K (2 * ν) W‖ ≤ B at h0
  change ‖BesselConnection.firstDerivative (2 * ν) W‖ ≤ B at h1
  change ‖BesselConnection.secondDerivative (2 * ν) W‖ ≤ B at h2
  have hS := abs_sinh_le_cosh u
  have hMX : 1 ≤ M * X := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hX)]
  have hXsq : X ≤ X ^ 2 := by nlinarith
  have hsmall : 0 ≤ 10 * M ^ 2 * X ^ 2 - 1 := by nlinarith [sq_nonneg (M * X)]
  have hfirst : ‖watsonFirstKernel ν b t u‖ ≤ 2 * M * X * B := by
    unfold watsonFirstKernel
    rw [norm_mul, norm_watsonPhase, one_mul]
    calc
      _ ≤ ‖(W : ℂ) / 2 * BesselConnection.firstDerivative (2 * ν) W‖ +
          ‖Complex.I * (A : ℂ) * (Real.sinh u : ℂ) * BesselTransform.K (2 * ν) W‖ :=
        norm_add_le _ _
      _ = W / 2 * ‖BesselConnection.firstDerivative (2 * ν) W‖ +
          A * |Real.sinh u| * ‖BesselTransform.K (2 * ν) W‖ := by
        simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hW0, abs_of_nonneg hA0, one_mul]
        norm_num
      _ ≤ (M * X) * B + (M * X) * B := by
        apply add_le_add
        · exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
        · exact mul_le_mul (mul_le_mul hA hS (abs_nonneg _) (by positivity)) h0
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcoeff1 : W / 4 + A * W * |Real.sinh u| ≤ 2 * (M * X) ^ 2 := by
    have hm : A * W * |Real.sinh u| ≤ (M * X) ^ 2 := by
      calc
        _ ≤ M * (M * X) * X := by gcongr
        _ = _ := by ring
    nlinarith
  have hcoeff0 : A * |Real.sinh u| + A ^ 2 * |Real.sinh u| ^ 2 ≤ 2 * (M * X) ^ 2 := by
    have hm : A * |Real.sinh u| ≤ M * X := mul_le_mul hA hS (abs_nonneg _) (by positivity)
    have hs2 := pow_le_pow_left₀ (mul_nonneg hA0 (abs_nonneg _)) hm 2
    nlinarith
  have hsecond : ‖watsonSecondKernel ν b t u‖ ≤ 5 * (M * X) ^ 2 * B := by
    unfold watsonSecondKernel
    rw [norm_mul, norm_watsonPhase, one_mul]
    calc
      _ ≤ ‖(W : ℂ) ^ 2 / 4 * BesselConnection.secondDerivative (2 * ν) W‖ +
          ‖((W : ℂ) / 4 + Complex.I * (A : ℂ) * W * (Real.sinh u : ℂ)) *
            BesselConnection.firstDerivative (2 * ν) W‖ +
          ‖(Complex.I * (A : ℂ) * (Real.sinh u : ℂ) -
            (A : ℂ) ^ 2 * (Real.sinh u : ℂ) ^ 2) * BesselTransform.K (2 * ν) W‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ W ^ 2 / 4 * ‖BesselConnection.secondDerivative (2 * ν) W‖ +
          (W / 4 + A * W * |Real.sinh u|) * ‖BesselConnection.firstDerivative (2 * ν) W‖ +
          (A * |Real.sinh u| + A ^ 2 * |Real.sinh u| ^ 2) * ‖BesselTransform.K (2 * ν) W‖ := by
        simp only [norm_mul, norm_div, norm_pow]
        apply add_le_add
        · apply add_le_add
          · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
            norm_num
          · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            convert! norm_add_le ((W : ℂ) / 4)
              (Complex.I * (A : ℂ) * W * (Real.sinh u : ℂ)) using 1 <;>
              norm_num only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg hW0, abs_of_nonneg hA0, one_mul,
                show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
        · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          convert! norm_sub_le (Complex.I * (A : ℂ) * (Real.sinh u : ℂ))
            ((A : ℂ) ^ 2 * (Real.sinh u : ℂ) ^ 2) using 1 <;>
            simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hA0, one_mul]
      _ ≤ (M * X) ^ 2 * B + (2 * (M * X) ^ 2) * B + (2 * (M * X) ^ 2) * B := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul (by nlinarith [pow_le_pow_left₀ hW0 hW 2]) h2
              (norm_nonneg _) (by positivity)
          · exact mul_le_mul hcoeff1 h1 (norm_nonneg _) (by positivity)
        · exact mul_le_mul hcoeff0 h0 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have htarget : (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) * watsonEnvelope c u =
      10 * M ^ 2 * X ^ 2 * B := by unfold watsonEnvelope X B; ring
  simp only [htarget]
  refine ⟨?_, hfirst.trans ?_, hsecond.trans ?_⟩
  · unfold watsonKernel
    rw [norm_mul, norm_watsonPhase, one_mul]
    change ‖BesselTransform.K (2 * ν) W‖ ≤ 10 * M ^ 2 * X ^ 2 * B
    exact h0.trans (show B ≤ 10 * M ^ 2 * X ^ 2 * B by nlinarith [mul_nonneg hsmall hB])
  · nlinarith [mul_nonneg (show 0 ≤ 10 * (M * X) ^ 2 - 2 * M * X by nlinarith) hB]
  · nlinarith [mul_nonneg (sq_nonneg (M * X)) hB]

theorem watson_local_integrable_bound (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∃ (S : Set ℝ) (bound : ℝ → ℝ), S ∈ 𝓝 t ∧ Integrable bound ∧
      ∀ s ∈ S, ∀ u : ℝ,
        ‖watsonKernel ν b s u‖ ≤ bound u ∧
        ‖watsonFirstKernel ν b s u‖ ≤ bound u ∧
        ‖watsonSecondKernel ν b s u‖ ≤ bound u := by
  let c := watsonC b t / 2
  let M := 1 + watsonC b t + watsonA b t
  have hC0 : 0 < watsonC b t := by unfold watsonC; positivity
  have hA0 : 0 < watsonA b t := by unfold watsonA; positivity
  have hc : 0 < c := half_pos hC0
  have hM : 1 ≤ M := by dsimp [M]; linarith
  let S := {s : ℝ | c ≤ watsonC b s ∧ watsonC b s ≤ M ∧ watsonA b s ≤ M}
  have hCn : {s : ℝ | watsonC b s ∈ Ioo c M} ∈ 𝓝 t := by
    exact (hasDerivAt_watsonC b t).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by dsimp [c]; linarith) (by dsimp [M]; linarith))
  have hAn : {s : ℝ | watsonA b s ∈ Iio M} ∈ 𝓝 t := by
    exact (hasDerivAt_watsonA b t).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by dsimp [M]; linarith))
  have hS : S ∈ 𝓝 t := by
    filter_upwards [hCn, hAn] with s hcs has
    exact ⟨hcs.1.le, hcs.2.le, has.le⟩
  refine ⟨S, fun u => (10 * M ^ 2 * watsonBoundConstant (2 * ν) c) *
      watsonEnvelope c u, hS, (integrable_watsonEnvelope hc).const_mul _, ?_⟩
  intro s hs u
  exact watson_kernels_uniform_bound ν hb hc hM hs.1 hs.2.1 hs.2.2 u

theorem watson_kernels_integrable (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (watsonKernel ν b t) ∧ Integrable (watsonFirstKernel ν b t) ∧
      Integrable (watsonSecondKernel ν b t) := by
  obtain ⟨S, bound, hS, hbound, hnorm⟩ := watson_local_integrable_bound ν hb t
  have ht : t ∈ S := mem_of_mem_nhds hS
  exact ⟨hbound.mono' (continuous_watsonKernel ν hb t).aestronglyMeasurable
      (Eventually.of_forall (fun u => (hnorm t ht u).1)),
    hbound.mono' (continuous_watsonFirstKernel ν hb t).aestronglyMeasurable
      (Eventually.of_forall (fun u => (hnorm t ht u).2.1)),
    hbound.mono' (continuous_watsonSecondKernel ν hb t).aestronglyMeasurable
      (Eventually.of_forall (fun u => (hnorm t ht u).2.2))⟩

def watsonIntegral (ν : ℂ) (b t : ℝ) : ℂ := ∫ u : ℝ, watsonKernel ν b t u
def watsonFirstIntegral (ν : ℂ) (b t : ℝ) : ℂ := ∫ u : ℝ, watsonFirstKernel ν b t u
def watsonSecondIntegral (ν : ℂ) (b t : ℝ) : ℂ := ∫ u : ℝ, watsonSecondKernel ν b t u

theorem hasDerivAt_watsonIntegral (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (watsonIntegral ν b) (watsonFirstIntegral ν b t) t := by
  obtain ⟨S, bound, hS, hbound, hnorm⟩ := watson_local_integrable_bound ν hb t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => watsonKernel ν b s u)
    (F' := fun s u => watsonFirstKernel ν b s u) hS
    (Eventually.of_forall (fun s => (continuous_watsonKernel ν hb s).aestronglyMeasurable))
    (watson_kernels_integrable ν hb t).1
    (continuous_watsonFirstKernel ν hb t).aestronglyMeasurable
    (Eventually.of_forall (fun u s hs => (hnorm s hs u).2.1)) hbound
    (Eventually.of_forall (fun u s _ => hasDerivAt_watsonKernel ν hb s u))).2

theorem hasDerivAt_watsonFirstIntegral (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (watsonFirstIntegral ν b) (watsonSecondIntegral ν b t) t := by
  obtain ⟨S, bound, hS, hbound, hnorm⟩ := watson_local_integrable_bound ν hb t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => watsonFirstKernel ν b s u)
    (F' := fun s u => watsonSecondKernel ν b s u) hS
    (Eventually.of_forall (fun s => (continuous_watsonFirstKernel ν hb s).aestronglyMeasurable))
    (watson_kernels_integrable ν hb t).2.1
    (continuous_watsonSecondKernel ν hb t).aestronglyMeasurable
    (Eventually.of_forall (fun u s hs => (hnorm s hs u).2.2)) hbound
    (Eventually.of_forall (fun u s _ => hasDerivAt_watsonFirstKernel ν hb s u))).2

end

end Erdos287.KuznetsovRadial
