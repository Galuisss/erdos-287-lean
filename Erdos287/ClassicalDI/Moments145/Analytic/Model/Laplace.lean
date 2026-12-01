import Erdos287.ClassicalDI.Moments145.Analytic.Model.Derivative

/-! Absolute Fubini for the one-coordinate rational Mellin kernel. -/

namespace Erdos287.ClassicalDI.Moments145.Analytic.Model

noncomputable section

variable [KernelData.Profile]

open Erdos287.SieveModelIntegral

open Complex MeasureTheory Set Filter KernelData.Coefficients

def laplaceIntegrand (a b : ℝ → ℂ) (u : ℝ) (st : ℝ × ℝ) : ℂ :=
  a st.1 * b st.2 * KernelData.Coefficients.mellinExponential u st.1 * KernelData.Coefficients.mellinExponential u st.2

theorem laplaceIntegrand_integrable {a b : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) :
    Integrable (Function.uncurry (laplaceIntegrand a b))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
  have hExp : IntegrableOn (fun u : ℝ => Real.exp (-2 * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hmajor := hExp.mul_prod (ha.norm.mul_prod hb.norm)
  apply hmajor.mono'
  · have hmA : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => a x.2.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) :=
      ha.aestronglyMeasurable.comp_fst.comp_snd
    have hmB : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => b x.2.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) :=
      hb.aestronglyMeasurable.comp_snd.comp_snd
    have hc : Continuous (fun x : ℝ × (ℝ × ℝ) =>
        KernelData.Coefficients.mellinExponential x.1 x.2.1 * KernelData.Coefficients.mellinExponential x.1 x.2.2) := by
      unfold KernelData.Coefficients.mellinExponential
      fun_prop
    convert (hmA.mul hmB).mul hc.aestronglyMeasurable using 1
    ext x
    dsimp [Function.uncurry, laplaceIntegrand]
    ring
  · apply Eventually.of_forall
    rintro ⟨u, s, t⟩
    dsimp [Function.uncurry, laplaceIntegrand]
    rw [norm_mul, norm_mul, norm_mul, KernelData.Coefficients.mellinExponential_norm, KernelData.Coefficients.mellinExponential_norm,
      show -2 * u = -u + -u by ring, Real.exp_add]
    exact le_of_eq (by ring)

theorem rational_laplace_identity {a b : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b) :
    (∫ st : ℝ × ℝ, a st.1 * b st.2 / (frequency st.1 + frequency st.2)) =
      ∫ u in Ioi (0 : ℝ),
        (∫ s, a s * KernelData.Coefficients.mellinExponential u s) * (∫ t, b t * KernelData.Coefficients.mellinExponential u t) := by
  have hswap := integral_integral_swap (laplaceIntegrand_integrable ha hb)
  have hinner (st : ℝ × ℝ) :
      (∫ u in Ioi (0 : ℝ), laplaceIntegrand a b u st) =
        a st.1 * b st.2 / (frequency st.1 + frequency st.2) := by
    have heq : (fun u : ℝ => laplaceIntegrand a b u st) =
        fun u => (a st.1 * b st.2) * (KernelData.Coefficients.mellinExponential u st.1 * KernelData.Coefficients.mellinExponential u st.2) := by
      funext u
      unfold laplaceIntegrand
      ring
    rw [heq, integral_const_mul, laplace_kernel]
    rfl
  have houter (u : ℝ) : (∫ st : ℝ × ℝ, laplaceIntegrand a b u st) =
      (∫ s, a s * KernelData.Coefficients.mellinExponential u s) * (∫ t, b t * KernelData.Coefficients.mellinExponential u t) := by
    rw [← integral_prod_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro st
    unfold laplaceIntegrand
    ring
  calc
    _ = ∫ st : ℝ × ℝ, ∫ u in Ioi (0 : ℝ), laplaceIntegrand a b u st := by
      simp_rw [hinner]
    _ = ∫ u in Ioi (0 : ℝ), ∫ st : ℝ × ℝ, laplaceIntegrand a b u st := hswap.symm
    _ = _ := by simp_rw [houter]

theorem one_coordinate_model_integral {h : ℝ} (hh : 0 < h) (j l : ℕ) :
    (∫ st : ℝ × ℝ, KernelData.Coefficients.mellinDensity h j st.1 * KernelData.Coefficients.mellinDensity h l st.2 *
      rationalKernel st.1 st.2) =
      ∫ u in Ioi (0 : ℝ), (KernelData.Coefficients.gridFactor j (u / h) : ℂ) * (KernelData.Coefficients.gridFactor l (u / h) : ℂ) := by
  have heq : (fun st : ℝ × ℝ => KernelData.Coefficients.mellinDensity h j st.1 * KernelData.Coefficients.mellinDensity h l st.2 *
      rationalKernel st.1 st.2) =
      fun st => weightedDensity h j 1 st.1 * weightedDensity h l 1 st.2 /
        (frequency st.1 + frequency st.2) := by
    funext st
    unfold rationalKernel weightedDensity
    simp only [pow_one]
    ring
  rw [heq, rational_laplace_identity (firstDensity_integrable hh j) (firstDensity_integrable hh l)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [← gridFactor_mellin_inverse hh j hu, ← gridFactor_mellin_inverse hh l hu]

end

end Erdos287.ClassicalDI.Moments145.Analytic.Model
