module

public import Erdos287.DoubleHeight.FourierTensor
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine Bochner Fourier tensor expansion against two continuous height kernels. -/

@[expose] public section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set
open scoped FourierTransform

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [CompleteSpace G]

def logKernelAverage (χ : ℝ → ℝ) (K : ℝ → E) (t : ℝ) : E := ∫ u : ℝ, logProbe χ t u • K u

lemma integrable_logProbe_kernel {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {K : ℝ → E} (hK : Continuous K) (t : ℝ) : Integrable (fun u : ℝ => logProbe χ t u • K u) := by
  have hc : Continuous (fun u : ℝ => logProbe χ t u • K u) := by unfold logProbe; fun_prop
  have hs : HasCompactSupport (fun u : ℝ => logProbe χ t u • K u) := by
    apply HasCompactSupport.of_support_subset_isCompact hcχ.isCompact
    intro u hu
    apply subset_tsupport
    intro hzero
    exact hu (by simp only [logProbe, hzero, Complex.ofReal_zero, zero_mul, zero_smul])
  exact hc.integrable_of_hasCompactSupport hs

lemma integrable_cutoff_kernel_norm {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {K : ℝ → E} (hK : Continuous K) : Integrable (fun u : ℝ => |χ u| * ‖K u‖) := by
  have hi := (integrable_logProbe_kernel hχ hcχ hK 0).norm
  simpa only [norm_smul, logProbe_norm] using hi

lemma continuous_logKernelAverage {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {K : ℝ → E} (hK : Continuous K) : Continuous (logKernelAverage χ K) := by
  apply continuous_of_dominated (bound := fun u => |χ u| * ‖K u‖)
  · intro t
    exact (integrable_logProbe_kernel hχ hcχ hK t).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall (fun u => by rw [norm_smul, logProbe_norm])
  · exact integrable_cutoff_kernel_norm hχ hcχ hK
  · exact Filter.Eventually.of_forall (fun u => by unfold logProbe; fun_prop)

lemma integrable_fourier_bilinear_tensor (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {K : ℝ → E} {L : ℝ → F} (hK : Continuous K) (hL : Continuous L) (M : E →L[ℂ] F →L[ℂ] G) :
    Integrable (fun p : Plane × (ℝ × ℝ) => (𝓕 B) p.1 •
      M (logProbe χ (p.1 0) p.2.1 • K p.2.1) (logProbe ψ (p.1 1) p.2.2 • L p.2.2))
      ((volume : Measure Plane).prod ((volume : Measure ℝ).prod volume)) := by
  have hiK := integrable_cutoff_kernel_norm hχ hcχ hK
  have hiL := integrable_cutoff_kernel_norm hψ hcψ hL
  have hF : Integrable (fun ξ : Plane => ‖(𝓕 B) ξ‖) (volume : Measure Plane) := (𝓕 B).integrable.norm
  have hprod := hF.mul_prod ((hiK.mul_prod hiL).const_mul ‖M‖)
  have hcont : Continuous (fun p : Plane × (ℝ × ℝ) => (𝓕 B) p.1 •
      M (logProbe χ (p.1 0) p.2.1 • K p.2.1) (logProbe ψ (p.1 1) p.2.2 • L p.2.2)) := by
    unfold logProbe
    fun_prop
  apply hprod.mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  rw [norm_smul]
  have hh := M.le_opNorm₂ (logProbe χ (p.1 0) p.2.1 • K p.2.1)
    (logProbe ψ (p.1 1) p.2.2 • L p.2.2)
  simp only [norm_smul, logProbe_norm] at hh
  have hm := mul_le_mul_of_nonneg_left hh (norm_nonneg ((𝓕 B) p.1))
  convert hm using 1 <;> ring

/-- An absolutely convergent separated expansion for every compact smooth two-height test. -/
theorem fourier_bilinear_tensor (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    {K : ℝ → E} {L : ℝ → F} (hK : Continuous K) (hL : Continuous L) (M : E →L[ℂ] F →L[ℂ] G) :
    (∫ p : ℝ × ℝ, B !₂[p.1, p.2] • M (K p.1) (L p.2)) =
      ∫ ξ : Plane, (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1)) := by
  have hi := integrable_fourier_bilinear_tensor B hχ hψ hcχ hcψ hK hL M
  have hpoint (p : ℝ × ℝ) : B !₂[p.1, p.2] • M (K p.1) (L p.2) =
      ∫ ξ : Plane, (𝓕 B) ξ • M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2) := by
    have he := fourier_tensor_decomposition B χ ψ hχone hψone p.1 p.2
    rw [he, ← integral_smul_const]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ξ
    dsimp only
    rw [star_logProbe, neg_neg]
    simp only [map_smul, smul_apply, smul_smul]
    congr 1
    ring
  have hsep (ξ : Plane) : (∫ p : ℝ × ℝ, (𝓕 B) ξ •
      M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) =
      (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1)) := by
    rw [integral_smul]
    congr 1
    exact integral_prod_bilin M (integrable_logProbe_kernel hχ hcχ hK _) (integrable_logProbe_kernel hψ hcψ hL _)
  calc
    _ = ∫ p : ℝ × ℝ, ∫ ξ : Plane, (𝓕 B) ξ •
        M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∫ ξ : Plane, ∫ p : ℝ × ℝ, (𝓕 B) ξ •
        M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2) :=
      (integral_integral_swap hi).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hsep)

end
end Erdos287.DoubleHeight
