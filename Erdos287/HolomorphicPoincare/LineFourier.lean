import Erdos287.HolomorphicPoincare.EndpointHolomorphic

/-! Exact horizontal Fourier unfolding for the genuine holomorphic integer-translate line series. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare
open scoped ComplexConjugate

lemma holomorphicLineKernel_integrable (n : ℕ) {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) :
    Integrable (holomorphicLineKernel n c y) := by
  have he : gaussianLineKernel n c 0 y = holomorphicLineKernel n c y := by
    funext t
    simp [gaussianLineKernel]
  rw [← he]
  exact gaussianLineKernel_integrable n hc (le_refl (0 : ℝ)) hy


lemma holomorphicLineKernel_phase_integrable (n : ℕ) {c y : ℝ} (hc : c ≠ 0)
    (hy : 0 < y) (s : ℝ) (m : ℤ) :
    Integrable (fun t : ℝ => holomorphicLineKernel n c y (t + s) * phase (-m) t) := by
  have hi := (holomorphicLineKernel_integrable n hc hy).comp_add_right s
  apply hi.norm.mono'
  · have hH : Continuous (holomorphicLineKernel n c y) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_holomorphicLineKernel n c hy t).continuousAt
    exact ((hH.comp (continuous_id.add continuous_const)).mul (phase_continuous _)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by rw [norm_mul, norm_phase, mul_one])

theorem fourierCoefficient_shiftedLineSeries (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ)
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (shiftedLineSeries n c s) m hy =
      ∫ t : ℝ, holomorphicLineKernel n c y (t + s) * phase (-m) t := by
  let F : ℝ → ℂ := fun t => holomorphicLineKernel n c y (t + s) * phase (-m) t
  have hF : Integrable F := holomorphicLineKernel_phase_integrable n hc hy s m
  have he (k : ℤ) (x : ℝ) : shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x =
      F (x + k) := by
    simp only [shiftedLineKernel_eq, horocyclePoint_re, horocyclePoint_im, F, phase_add_int]
  have hint (k : ℤ) : IntegrableOn
      (fun x => shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x) (Ioc (0 : ℝ) 1) :=
    (((shiftedLineKernel_mdifferentiable n c s k).continuous.comp
      (horocyclePoint_continuous hy)).mul (phase_continuous _)).integrableOn_Ioc
  have habs : Summable (fun k : ℤ => ∫ x in Ioc (0 : ℝ) 1,
      ‖shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x‖) := by
    have hh := hF.norm.hasSum_intervalIntegral_comp_add_int
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
    simpa only [he] using hh.summable
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, ∑' k : ℤ,
        shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x := by
      congr 1
      funext x
      exact tsum_mul_right.symm
    _ = ∑' k : ℤ, ∫ x in Ioc (0 : ℝ) 1,
        shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x :=
      (integral_tsum_of_summable_integral_norm hint habs).symm
    _ = _ := by
      have hh := hF.hasSum_intervalIntegral_comp_add_int
      simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
      simpa only [he] using hh.tsum_eq

lemma integral_shifted_holomorphicLineKernel_phase (n : ℕ) (c s : ℝ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, holomorphicLineKernel n c y (t + s) * phase (-m) t) =
      phase m s * ∫ t : ℝ, holomorphicLineKernel n c y t * phase (-m) t := by
  have he (t : ℝ) : holomorphicLineKernel n c y (t + s) * phase (-m) t =
      phase m s * (holomorphicLineKernel n c y (t + s) * phase (-m) (t + s)) := by
    rw [phase_add]
    have hh := phase_neg_mul m s
    linear_combination -(holomorphicLineKernel n c y (t + s) * phase (-m) t) * hh
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_const_mul]
  change phase m s * (∫ t : ℝ, (fun u => holomorphicLineKernel n c y u * phase (-m) u) (t + s)) = _
  congr 1
  exact integral_add_right_eq_self
    (fun u : ℝ => holomorphicLineKernel n c y u * phase (-m) u) s

lemma holomorphicLineKernel_phase_eq_geometric (n : ℕ) {c y : ℝ} (hc : c ≠ 0)
    (hy : 0 < y) (m : ℤ) (t : ℝ) :
    holomorphicLineKernel n c y t * phase (-m) t =
      (c : ℂ) ^ 2 * geometricKernel 1 n m c hc hy t := by
  have hh := gaussianGeometricKernel_eq_line n 0 hc hy t
  simp only [neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one,
    gaussianLineKernel, zero_mul] at hh
  have hm : geometricKernel 1 n m c hc hy t = geometricKernel 1 n 0 c hc hy t * phase (-m) t := by
    simp only [geometricKernel, neg_zero, phase_zero, mul_one]
  rw [hm, hh]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp

end

end Erdos287.HolomorphicPoincare
