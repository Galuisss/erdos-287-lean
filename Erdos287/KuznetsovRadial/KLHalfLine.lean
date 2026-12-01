import Erdos287.KuznetsovRadial.KLAbelInversion

/-! The standard positive-half-line normalization of genuine KL Abel inversion. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma kontorovichTransform_neg (f : ℝ → ℂ) (t : ℝ) :
    kontorovichTransform f (-t) = kontorovichTransform f t := by
  unfold kontorovichTransform
  simp only [Complex.ofReal_neg, neg_mul, BesselTransform.K_neg_order]

lemma klAbelSpectralIntegrand_exp (f : ℝ → ℂ) (x θ t : ℝ) :
    klAbelSpectralIntegrand f x θ t =
      (-2 * (t : ℂ)) * Complex.exp (-((2 * θ * t : ℝ) : ℂ)) *
        BesselTransform.K ((t : ℂ) * Complex.I) x * kontorovichTransform f t := by
  unfold klAbelSpectralIntegrand weightedImaginaryK
  have he : (Real.exp (-θ * t) : ℂ) * (Real.exp (-θ * t) : ℂ) =
      Complex.exp (-((2 * θ * t : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -θ * t + -θ * t = -(2 * θ * t) by ring,
      Complex.ofReal_exp, Complex.ofReal_neg]
  calc
    _ = (-2 * (t : ℂ)) * ((Real.exp (-θ * t) : ℂ) * (Real.exp (-θ * t) : ℂ)) *
        BesselTransform.K ((t : ℂ) * Complex.I) x * kontorovichTransform f t := by ring
    _ = _ := by rw [he]

lemma klAbelSpectralIntegrand_pair (f : ℝ → ℂ) (x θ t : ℝ) :
    klAbelSpectralIntegrand f x θ t + klAbelSpectralIntegrand f x θ (-t) =
      4 * ((t : ℂ) * Complex.sinh ((2 * θ * t : ℝ) : ℂ) *
        BesselTransform.K ((t : ℂ) * Complex.I) x * kontorovichTransform f t) := by
  rw [klAbelSpectralIntegrand_exp, klAbelSpectralIntegrand_exp,
    kontorovichTransform_neg]
  simp only [Complex.ofReal_neg, neg_mul, BesselTransform.K_neg_order]
  rw [show -((2 * θ * -t : ℝ) : ℂ) = ((2 * θ * t : ℝ) : ℂ) by push_cast; ring,
    Complex.sinh]
  ring

theorem klAbelSpectralIntegral_eq_halfLine {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U)
    {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    klAbelSpectralIntegral f x θ = (2 / Real.pi ^ 2 : ℂ) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.sinh ((2 * θ * t : ℝ) : ℂ) *
        BesselTransform.K ((t : ℂ) * Complex.I) x * kontorovichTransform f t := by
  let G := klAbelSpectralIntegrand f x θ
  have hG : Integrable G := klAbelSpectralIntegrand_integrable hf hl hcut hx hθ
  have hn : (∫ t in Ioi (0 : ℝ), G (-t)) = ∫ t in Iic (0 : ℝ), G t := by
    simpa only [neg_zero] using integral_comp_neg_Ioi (0 : ℝ) G
  have hsplit : (∫ t : ℝ, G t) = 4 * ∫ t in Ioi (0 : ℝ),
      (t : ℂ) * Complex.sinh ((2 * θ * t : ℝ) : ℂ) *
        BesselTransform.K ((t : ℂ) * Complex.I) x * kontorovichTransform f t := by
    calc
      _ = (∫ t in Iic (0 : ℝ), G t) + ∫ t in Ioi (0 : ℝ), G t :=
        (intervalIntegral.integral_Iic_add_Ioi hG.integrableOn hG.integrableOn).symm
      _ = ∫ t in Ioi (0 : ℝ), G t + G (-t) := by
        rw [integral_add hG.integrableOn hG.comp_neg.integrableOn, hn, add_comm]
      _ = _ := by
        simp only [G, klAbelSpectralIntegrand_pair]
        rw [integral_const_mul]
  rw [klAbelSpectralIntegral]
  change (1 / (2 * Real.pi ^ 2) : ℂ) * (∫ t : ℝ, G t) = _
  rw [hsplit]
  ring

/-- Actual KL inversion in the standard positive spectral parameter and exact `2/π²`
normalization; the Abel cutoff tends to the endpoint from inside the convergence strip. -/
theorem kontorovich_lebedev_abel_inversion_halfLine {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a : ℝ => (2 / Real.pi ^ 2 : ℂ) * ∫ t in Ioi (0 : ℝ),
      (t : ℂ) * Complex.sinh ((2 * klAbelAngle a * t : ℝ) : ℂ) *
        BesselTransform.K ((t : ℂ) * Complex.I) x * kontorovichTransform f t)
      (𝓝[>] 0) (𝓝 (f x)) := by
  apply (kontorovich_lebedev_abel_inversion hf hl hcut hx).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact klAbelSpectralIntegral_eq_halfLine hf hl hcut hx (klAbelAngle_mem ha)

end

end Erdos287.KuznetsovRadial
