import Erdos287.SieveModelIntegral.Density

/-! Mellin inversion for the actual one-dimensional derivative profiles. -/

namespace Erdos287.SieveModelIntegral

noncomputable section

open Complex MeasureTheory Set Filter BFMCoefficients KernelIntegrals Metric

lemma mellinExponential_hasDerivAt (t s : ℝ) :
    HasDerivAt (fun u : ℝ => mellinExponential u s)
      (-(frequency s) * mellinExponential t s) t := by
  have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      Complex.ofRealCLM.hasDerivAt (x := t)
  have hlin : HasDerivAt (fun u : ℝ => -(frequency s * (u : ℂ))) (-(frequency s)) t := by
    simpa only [mul_one, Pi.neg_apply] using! (hid.const_mul (frequency s)).neg
  simpa only [mellinExponential, frequency, mul_comm] using! hlin.cexp

lemma inverseIntegrand_hasDerivAt (h : ℝ) (j : ℕ) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => mellinDensity h j s * mellinExponential u s)
      (-(weightedDensity h j 1 s * mellinExponential t s)) t := by
  have hd := (mellinExponential_hasDerivAt t s).const_mul (mellinDensity h j s)
  simpa only [weightedDensity, pow_one, mul_neg, neg_mul, mul_assoc] using! hd

theorem mellinIntegral_hasDerivAt {h : ℝ} (hh : 0 < h) (j : ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ s, mellinDensity h j s * mellinExponential t s)
      (∫ s, -(weightedDensity h j 1 s * mellinExponential t₀ s)) t₀ := by
  have hD := firstDensity_integrable hh j
  have hbound : Integrable (fun s => Real.exp (1 - t₀) * ‖weightedDensity h j 1 s‖) :=
    hD.norm.const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s => mellinDensity h j s * mellinExponential t s)
    (F' := fun t s => -(weightedDensity h j 1 s * mellinExponential t s))
    (s := ball t₀ 1) (bound := fun s => Real.exp (1 - t₀) * ‖weightedDensity h j 1 s‖)
    (ball_mem_nhds t₀ (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (mellinIntegrand_integrable hh j t).aestronglyMeasurable)
    (mellinIntegrand_integrable hh j t₀)
    ((hD.aestronglyMeasurable.mul (by unfold mellinExponential; fun_prop)).neg)
    (Eventually.of_forall fun s t ht => by
      rw [norm_neg, norm_mul, mellinExponential_norm]
      have hdist : |t - t₀| < 1 := by simpa only [mem_ball, Real.dist_eq] using ht
      have hneg : -t ≤ 1 - t₀ := by have := (abs_lt.mp hdist).1; linarith
      have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg)
        (norm_nonneg (weightedDensity h j 1 s))
      simpa only [mul_comm] using he)
    hbound (Eventually.of_forall fun s t _ => inverseIntegrand_hasDerivAt h j t s)
  exact h.2

/-- The first Mellin frequency moment inverts to the true grid factor on the positive axis. -/
theorem gridFactor_mellin_inverse {h : ℝ} (hh : 0 < h) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    (gridFactor j (t / h) : ℂ) = ∫ s, weightedDensity h j 1 s * mellinExponential t s := by
  have hIntegral := mellinIntegral_hasDerivAt hh j t
  have heq : (fun u : ℝ => ∫ s, mellinDensity h j s * mellinExponential u s) =
      fun u => (smoothPrimitive h j u : ℂ) := by
    funext u
    exact (smoothPrimitive_mellin_inverse hh j u).symm
  rw [heq] at hIntegral
  have hPrimitive : HasDerivAt (fun u : ℝ => (smoothPrimitive h j u : ℂ))
      (-(gridFactor j (t / h) : ℂ)) t := by
    simpa only [Complex.ofReal_neg] using! (smoothPrimitive_hasDerivAt_pos hh j ht).ofReal_comp
  have he := hIntegral.unique hPrimitive
  rw [integral_neg] at he
  exact (neg_injective he).symm

end

end Erdos287.SieveModelIntegral
