import Erdos287.KuznetsovRadial.SameSignHeatDerivative
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion

/-! Absolute Fourier and convolution pairings for the actual same-sign inversion. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform ComplexConjugate Convolution

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma fourier_conj_eq_conj_fourierInv (f : ℝ → ℂ) (w : ℝ) :
    𝓕 (fun x : ℝ => conj (f x)) w = conj (𝓕⁻ f w) := by
  rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
    congr 2
    push_cast
    ring)

/-- The ordinary integral Parseval identity, using actual `L¹` Fourier inversion. -/
theorem integral_mul_conj_eq_fourier {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfg : Integrable (𝓕 g)) (hcg : Continuous g) :
    (∫ x : ℝ, f x * conj (g x)) = ∫ w : ℝ, 𝓕 f w * conj (𝓕 g w) := by
  have hc : Integrable (fun w : ℝ => conj (𝓕 g w)) := by
    have hh := Complex.conjCLE.toContinuousLinearMap.integrable_comp hfg
    change Integrable (fun w : ℝ => Complex.conjCLE (𝓕 g w)) at hh
    simpa only [Complex.conjCLE_apply] using hh
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hc
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    rfl
  rw [hflip] at hh
  change (∫ w : ℝ, 𝓕 f w * conj (𝓕 g w)) =
    ∫ x : ℝ, f x * 𝓕 (fun w : ℝ => conj (𝓕 g w)) x at hh
  have hinv : 𝓕⁻ (𝓕 g) = g := funext (fun x => hg.fourierInv_fourier_eq hfg hcg.continuousAt)
  simp_rw [fourier_conj_eq_conj_fourierInv, hinv] at hh
  exact hh.symm

def convolutionPairKernel (k f g : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (f p.2 * k (p.1 - p.2)) * conj (g p.1)

theorem integrable_convolutionPairKernel {k f g : ℝ → ℂ} (hk : Integrable k) (hf : Integrable f)
    (hmg : AEStronglyMeasurable g) {B : ℝ} (hB : ∀ x : ℝ, ‖g x‖ ≤ B) :
    Integrable (convolutionPairKernel k f g) (volume.prod volume) := by
  have hi := hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hk
  have hb := hf.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk.norm
  have hm : AEStronglyMeasurable (convolutionPairKernel k f g) (volume.prod volume) := by
    exact hi.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hmg.comp_fst)
  apply (hb.const_mul B).mono' hm
  exact Eventually.of_forall (fun p => by
    simp only [convolutionPairKernel, norm_mul, Complex.norm_conj, ContinuousLinearMap.mul_apply']
    calc
      _ ≤ (‖f p.2‖ * ‖k (p.1 - p.2)‖) * B :=
        mul_le_mul_of_nonneg_left (hB p.1) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring)

theorem integral_convolutionPairKernel {k f g : ℝ → ℂ} (hk : Integrable k) (hf : Integrable f)
    (hmg : AEStronglyMeasurable g) {B : ℝ} (hB : ∀ x : ℝ, ‖g x‖ ≤ B) :
    (∫ p : ℝ × ℝ, convolutionPairKernel k f g p ∂volume.prod volume) =
      ∫ x : ℝ, (f ⋆[ContinuousLinearMap.mul ℂ ℂ] k) x * conj (g x) := by
  rw [integral_prod _ (integrable_convolutionPairKernel hk hf hmg hB)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    dsimp only [convolutionPairKernel]
    rw [integral_mul_const]
    rfl)

/-- The genuine absolutely integrable convolution energy equals its actual Fourier multiplier. -/
theorem convolutionPairKernel_fourier {k f g : ℝ → ℂ} (hk : Integrable k) (hf : Integrable f)
    (hg : Integrable g) (hfg : Integrable (𝓕 g)) (hcg : Continuous g)
    {B : ℝ} (hB : ∀ x : ℝ, ‖g x‖ ≤ B) :
    (∫ p : ℝ × ℝ, convolutionPairKernel k f g p ∂volume.prod volume) =
      ∫ w : ℝ, (𝓕 f w * 𝓕 k w) * conj (𝓕 g w) := by
  rw [integral_convolutionPairKernel hk hf hg.aestronglyMeasurable hB,
    integral_mul_conj_eq_fourier (hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hk) hg hfg hcg]
  exact integral_congr_ae (Eventually.of_forall (fun w => by
    dsimp only
    rw [Real.fourier_mul_convolution_eq hf hk]))

end

end Erdos287.KuznetsovRadial
