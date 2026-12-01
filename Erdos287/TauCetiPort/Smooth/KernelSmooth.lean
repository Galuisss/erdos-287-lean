import Erdos287.TauCetiPort.Smooth.KernelEnvelope

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev kernelProductMeasure : Measure (ℤ × ℝ) :=
  (Measure.count : Measure ℤ).prod (volume.restrict (Ici (0 : ℝ)))

lemma ae_kernelParameter_nonneg : ∀ᵐ p : ℤ × ℝ ∂kernelProductMeasure, 0 ≤ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  exact .of_forall fun _ => ae_restrict_mem measurableSet_Ici

lemma fourierKernelIntegrand_joint_contDiff (ρ : ℤ → ℂ) (r : ℝ) (n : ℤ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => fourierKernelIntegrand ρ r (n, p.1) p.2) := by
  simp only [fourierKernelIntegrand, decayPhase_apply, smul_eq_mul]
  have hp : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.1) := contDiff_fst
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.im) :=
    Complex.imCLM.contDiff.comp contDiff_snd
  have hcosh : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ((Real.cosh (r * p.1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp (contDiff_const.mul hp))
  have hreal : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
      ((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh p.1 * p.2.im : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (Real.contDiff_cosh.comp hp)).mul him)
  have himag : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
      ((2 * Real.pi * (n : ℝ) * p.2.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hre)
  exact (contDiff_const.mul hcosh).mul ((himag.mul contDiff_const).sub hreal).cexp

lemma fourierKernelIntegrand_jet_continuous (ρ : ℤ → ℂ) (r : ℝ) (k : ℕ) (z : ℂ) :
    Continuous (fun p : ℤ × ℝ => iteratedFDeriv ℝ k (fourierKernelIntegrand ρ r p) z) := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  have h := continuous_iteratedFDeriv_slice (fourierKernelIntegrand_joint_contDiff ρ r n) k
  simpa only [Function.comp_def] using h.comp (f := fun v : ℝ => (v, z))
    (show Continuous (fun v : ℝ => (v, z)) from continuous_id.prodMk continuous_const)

/-- The Fourier--K reconstruction as one genuine absolutely convergent kernel integral. -/
def fourierKIntegral (ρ : ℤ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  ∫ p, fourierKernelIntegrand ρ r p z ∂kernelProductMeasure

/-- Local domination closes all spatial differentiations of the actual Fourier--K integral. -/
theorem fourierKIntegral_contDiffOn {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ ∞ (fourierKIntegral ρ r) {z : ℂ | b < z.im} := by
  apply contDiffOn_integral_of_dominated (bound := kernelJetEnvelope C r b)
    (isOpen_lt continuous_const Complex.continuous_im) (fourierKernelIntegrand_contDiff ρ r)
    (fun k z => (fourierKernelIntegrand_jet_continuous ρ r k z).aestronglyMeasurable)
    (kernelJetEnvelope_integrable C r hb)
  intro k
  filter_upwards [ae_kernelParameter_nonneg] with p hp z hz
  exact fourierKernelIntegrand_jet_le hC hρ hρ0 hb k hp hz.le

/-- The concrete reconstructed kernel is smooth at every point above the real axis. -/
theorem fourierKIntegral_contDiffAt {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ (fourierKIntegral ρ r) z := by
  exact (fourierKIntegral_contDiffOn hC hρ hρ0 r (half_pos hz)).contDiffAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by dsimp; linarith))

lemma fourierKernelIntegrand_integrable {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun p => fourierKernelIntegrand ρ r p z) kernelProductMeasure := by
  apply (kernelJetEnvelope_integrable C r hz 0).mono'
  · have hcont : Continuous (fun p : ℤ × ℝ => fourierKernelIntegrand ρ r p z) := by
      apply continuous_prod_of_discrete_left.mpr
      intro n
      exact (fourierKernelIntegrand_joint_contDiff ρ r n).continuous.comp (f := fun v : ℝ => (v, z))
        (show Continuous (fun v : ℝ => (v, z)) from continuous_id.prodMk continuous_const)
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_kernelParameter_nonneg] with p hp
    simpa only [norm_iteratedFDeriv_zero] using
      fourierKernelIntegrand_jet_le hC hρ hρ0 hz 0 hp le_rfl

end

end Erdos287.TauCetiPort.Smooth
