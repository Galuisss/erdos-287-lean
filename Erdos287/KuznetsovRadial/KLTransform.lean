import Erdos287.KuznetsovRadial.KAdditionDerivative
import Erdos287.KuznetsovRadial.KLApproximation
import Erdos287.KuznetsovRadial.DIWatsonCoordinates

/-! The concrete Kontorovich–Lebedev transform and its absolutely convergent Abel pairing. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def klHeightDensity (f : ℝ → ℂ) (y : ℝ) : ℂ := (1 / y : ℝ) • f y

def kontorovichTransform (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), klHeightDensity f y * BesselTransform.K ((t : ℂ) * Complex.I) y

def klAbelSpectralIntegrand (f : ℝ → ℂ) (x θ t : ℝ) : ℂ :=
  (-2 * (t : ℂ)) * weightedImaginaryK x θ t *
    ((Real.exp (-θ * t) : ℂ) * kontorovichTransform f t)

def klAbelSpectralIntegral (f : ℝ → ℂ) (x θ : ℝ) : ℂ :=
  (1 / (2 * Real.pi ^ 2) : ℂ) * ∫ t : ℝ, klAbelSpectralIntegrand f x θ t

theorem klHeightDensity_integrable {f : ℝ → ℂ} (hf : Continuous f) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U) :
    IntegrableOn (klHeightDensity f) (Ioi (0 : ℝ)) := by
  apply (integrable_comp_exp _).mp
  have hi := integrable_probe_exp hf hl hcut
  apply hi.congr
  apply Eventually.of_forall
  intro R
  simp only [klHeightDensity, smul_smul]
  rw [show Real.exp R * (1 / Real.exp R) = 1 by field_simp, one_smul]

lemma realK_antitone_argument (r : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    SpectralKernel.K r b ≤ SpectralKernel.K r a := by
  apply integral_mono (SpectralKernel.integrable_integrand r (ha.trans_le hab))
    (SpectralKernel.integrable_integrand r ha)
  intro u
  unfold SpectralKernel.integrand
  apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hab (Real.cosh_pos u).le]

theorem stronglyMeasurable_joint_imaginaryK :
    StronglyMeasurable (fun p : ℝ × ℝ => BesselTransform.K ((p.2 : ℂ) * Complex.I) p.1) := by
  have hi : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
      BesselTransform.kIntegrand ((q.1.2 : ℂ) * Complex.I) q.1.1 q.2) :=
    (show Continuous (fun q : (ℝ × ℝ) × ℝ =>
      BesselTransform.kIntegrand ((q.1.2 : ℂ) * Complex.I) q.1.1 q.2) by
        unfold BesselTransform.kIntegrand; fun_prop).stronglyMeasurable
  exact hi.integral_prod_right' (ν := volume.restrict (Ici (0 : ℝ)))

theorem kontorovichTransform_measurable {f : ℝ → ℂ} (hf : Continuous f) :
    Measurable (kontorovichTransform f) := by
  have hjoint := stronglyMeasurable_joint_imaginaryK.measurable
  have hfm := hf.measurable
  have hj : StronglyMeasurable (fun p : ℝ × ℝ =>
      klHeightDensity f p.1 * BesselTransform.K ((p.2 : ℂ) * Complex.I) p.1) := by
    apply Measurable.stronglyMeasurable
    unfold klHeightDensity
    fun_prop
  exact (hj.integral_prod_left' (μ := volume.restrict (Ioi (0 : ℝ)))).measurable

def klAbelDoubleIntegrand (f : ℝ → ℂ) (x θ : ℝ) (p : ℝ × ℝ) : ℂ :=
  klHeightDensity f p.1 * kAdditionDerivativeIntegrand x p.1 θ p.2

theorem klAbelDoubleIntegrand_measurable {f : ℝ → ℂ} (hf : Continuous f) {x : ℝ}
    (hx : 0 < x) (θ : ℝ) : Measurable (klAbelDoubleIntegrand f x θ) := by
  have hjoint := stronglyMeasurable_joint_imaginaryK.measurable
  have horderX := (BesselConnection.differentiable_K_order hx).continuous.measurable
  have hfm := hf.measurable
  unfold klAbelDoubleIntegrand klHeightDensity kAdditionDerivativeIntegrand weightedImaginaryK
  fun_prop

theorem klAbelDoubleIntegrand_integrable {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U)
    {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Integrable (klAbelDoubleIntegrand f x θ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  let δ := (|θ| + Real.pi / 2) / 2
  let β := δ - |θ|
  let C := 2 * (SpectralKernel.K 0 (x * Real.cos δ) * SpectralKernel.K 0 (l * Real.cos δ)) / β
  have habs : |θ| < Real.pi / 2 := abs_lt.mpr hθ
  have hgap : |θ| < δ := by dsimp [δ]; linarith
  have hδ : 0 ≤ δ := (abs_nonneg θ).trans hgap.le
  have hδpi : δ < Real.pi / 2 := by dsimp [δ]; linarith
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδpi⟩
  have hβ : 0 < β := sub_pos.mpr hgap
  have hmajor := (klHeightDensity_integrable hf hl hcut).norm.mul_prod
    ((integrable_exp_neg_abs hβ).const_mul C)
  apply hmajor.mono' (klAbelDoubleIntegrand_measurable hf hx θ).aestronglyMeasurable
  have hyAe := (Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := (volume : Measure ℝ))).ae
      (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hyAe] with p hp
  rcases p with ⟨y, t⟩
  have hy : 0 < y := hp
  by_cases hf0 : f y = 0
  · simp only [klAbelDoubleIntegrand, klHeightDensity, hf0, smul_zero, zero_mul, norm_zero]
    positivity
  have hly := (hcut y hf0).1
  have hCy : SpectralKernel.K 0 (y * Real.cos δ) ≤ SpectralKernel.K 0 (l * Real.cos δ) :=
    realK_antitone_argument 0 (mul_pos hl hcos) (mul_le_mul_of_nonneg_right hly hcos.le)
  have hd := kAdditionDerivative_uniform_bound hx hy hδ hδpi le_rfl hgap t
  have hD : ‖kAdditionDerivativeIntegrand x y θ t‖ ≤ C * Real.exp (-β * |t|) := by
    apply hd.trans
    dsimp only [C, β]
    gcongr
    exact BesselTransform.realK_nonneg _ _
  simp only [klAbelDoubleIntegrand, norm_mul]
  exact mul_le_mul_of_nonneg_left hD (norm_nonneg _)

lemma klAbelDoubleIntegrand_integral_height (f : ℝ → ℂ) (x θ t : ℝ) :
    (∫ y in Ioi (0 : ℝ), klAbelDoubleIntegrand f x θ (y, t)) =
      klAbelSpectralIntegrand f x θ t := by
  unfold klAbelSpectralIntegrand kontorovichTransform
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only [klAbelDoubleIntegrand, kAdditionDerivativeIntegrand, weightedImaginaryK]
  ring

theorem klAbelSpectralIntegrand_integrable {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U)
    {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Integrable (klAbelSpectralIntegrand f x θ) := by
  have hi := (klAbelDoubleIntegrand_integrable hf hl hcut hx hθ).integral_prod_right
  change Integrable (fun t => ∫ y in Ioi (0 : ℝ), klAbelDoubleIntegrand f x θ (y, t)) at hi
  simpa only [klAbelDoubleIntegrand_integral_height] using hi

/-- The spectral Abel integral is the actual K₁ addition kernel integrated against the
positive-height test, with every interchange justified by an explicit product majorant. -/
theorem klAbelSpectralIntegral_eq_additionKernel {f : ℝ → ℂ} (hf : Continuous f)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ y, f y ≠ 0 → l ≤ y ∧ y ≤ U)
    {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    klAbelSpectralIntegral f x θ = (1 / (2 * Real.pi ^ 2) : ℂ) *
      ∫ y in Ioi (0 : ℝ), klHeightDensity f y *
        (((2 * Real.pi * x * y * Real.sin (2 * θ) / kAdditionRadius x y θ ^ 2) *
          kOneMass (kAdditionRadius x y θ) : ℝ) : ℂ) := by
  rw [klAbelSpectralIntegral]
  congr 1
  simp_rw [← klAbelDoubleIntegrand_integral_height]
  have hswap := integral_integral_swap
    (f := fun y t => klAbelDoubleIntegrand f x θ (y, t))
    (klAbelDoubleIntegrand_integrable hf hl hcut hx hθ)
  rw [← hswap]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only [klAbelDoubleIntegrand]
  rw [integral_const_mul, integral_kAdditionDerivative hx hy hθ]

end

end Erdos287.KuznetsovRadial
