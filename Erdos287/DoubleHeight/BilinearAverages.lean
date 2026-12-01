module

public import Erdos287.DoubleHeight.BilinearTensor

/-! Absolute convergence of the Fourier average of actual separated height kernels. -/

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set
open scoped FourierTransform

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [CompleteSpace G]

lemma integrable_fourier_kernel_averages (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {K : ℝ → E} {L : ℝ → F} (hK : Continuous K) (hL : Continuous L) (M : E →L[ℂ] F →L[ℂ] G) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1))) := by
  have hi := (integrable_fourier_bilinear_tensor B hχ hψ hcχ hcψ hK hL M).integral_prod_left
  change Integrable (fun ξ : Plane => ∫ p : ℝ × ℝ, (𝓕 B) ξ •
    M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) at hi
  have he : (fun ξ : Plane => ∫ p : ℝ × ℝ, (𝓕 B) ξ •
      M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) =
      (fun ξ : Plane => (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1))) := by
    funext ξ
    rw [integral_smul]
    congr 1
    exact integral_prod_bilin M (integrable_logProbe_kernel hχ hcχ hK _) (integrable_logProbe_kernel hψ hcψ hL _)
  rw [he] at hi
  exact hi

end
end Erdos287.DoubleHeight
