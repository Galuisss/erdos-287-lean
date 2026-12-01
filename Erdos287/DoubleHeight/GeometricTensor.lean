import Erdos287.DoubleHeight.NativeProfiles
import Erdos287.DoubleHeight.GeometricIntegrability

/-! The Fourier tensor average is the explicit direct double-height geometric convolution. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped FourierTransform ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma nativeTensorProbe_norm (χ : ℝ → ℝ) (t s : ℝ) : ‖nativeTensorProbe χ t s‖ = ‖nativeTensorProbe χ 0 s‖ := by
  simp only [nativeTensorProbe, positiveProbe_norm]

lemma geometricProfileKernel_norm (g h : ℝ → ℂ) (α β x r s : ℝ) :
    ‖geometricProfileKernel g h α β x r s‖ =
      |1 / (r * Real.sqrt (1 + s ^ 2))| * ‖g r‖ * ‖h (x ^ 2 / (r * (1 + s ^ 2)))‖ := by
  simp only [geometricProfileKernel, norm_smul, norm_mul, Complex.norm_conj, Complex.norm_exp,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_self, sub_zero, add_zero, zero_add, Real.exp_zero, mul_one,
    Real.norm_eq_abs]
  norm_num <;> ring

lemma geometricTensor_kernel_norm (χ ψ : ℝ → ℝ) (ξ : Plane) (α β x r s : ℝ) :
    ‖geometricProfileKernel (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) α β x r s‖ =
      ‖geometricProfileKernel (nativeTensorProbe χ 0) (nativeTensorProbe ψ 0) α β x r s‖ := by
  simp only [geometricProfileKernel_norm, nativeTensorProbe_norm]

@[fun_prop] lemma measurable_positiveProbe_comp {X : Type*} [MeasurableSpace X]
    {χ : ℝ → ℝ} (hχ : Measurable χ) {t a : X → ℝ} (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun x => positiveProbe χ (t x) (a x)) := by
  unfold positiveProbe logProbe
  apply Measurable.ite (measurableSet_lt measurable_const ha)
  · fun_prop
  · exact measurable_const

lemma integrable_geometricTensor (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (α β x : ℝ) :
    Integrable (fun p : Plane × (ℝ × ℝ) => (𝓕 B) p.1 *
      geometricProfileKernel (nativeTensorProbe χ (p.1 0)) (nativeTensorProbe ψ (-p.1 1)) α β (x / (4 * Real.pi)) p.2.1 p.2.2)
      ((volume : Measure Plane).prod (volume : Measure (ℝ × ℝ))) := by
  have hbase : Integrable (fun p : ℝ × ℝ =>
      geometricProfileKernel (nativeTensorProbe χ 0) (nativeTensorProbe ψ 0) α β (x / (4 * Real.pi)) p.1 p.2) :=
    integrable_geometricProfileKernel (nativeTensorProbe_continuous hχ hsχ 0) (nativeTensorProbe_continuous hψ hsψ 0)
      (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
      (fun s hs => nativeTensorProbe_support hsχ 0 hs) (fun s hs => nativeTensorProbe_support hsψ 0 hs)
  have hF : Integrable (fun ξ : Plane => ‖(𝓕 B) ξ‖) (volume : Measure Plane) := (𝓕 B).integrable.norm
  have hm := hF.mul_prod hbase.norm
  have hmeas : Measurable (fun p : Plane × (ℝ × ℝ) => (𝓕 B) p.1 *
      geometricProfileKernel (nativeTensorProbe χ (p.1 0)) (nativeTensorProbe ψ (-p.1 1)) α β (x / (4 * Real.pi)) p.2.1 p.2.2) := by
    unfold geometricProfileKernel nativeTensorProbe
    fun_prop
  apply hm.mono' hmeas.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by rw [norm_mul, geometricTensor_kernel_norm])

lemma diGeometricProfile_integral_pair {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ r, g r ≠ 0 → l ≤ r ∧ r ≤ U) (hhcut : ∀ z, h z ≠ 0 → k ≤ z ∧ z ≤ V) (α β x : ℝ) :
    diGeometricProfile g h α β x =
      ∫ p : ℝ × ℝ, geometricProfileKernel g h α β (x / (4 * Real.pi)) p.1 p.2 := by
  have hi := integrable_geometricProfileKernel hg hh hl hk hgcut hhcut (α := α) (β := β) (x := x / (4 * Real.pi))
  have hz (r : ℝ) (hr : ¬0 < r) : g r = 0 := by
    by_contra hn
    have hs := (hgcut r hn).1
    linarith
  change (∫ r in Ioi (0 : ℝ), ∫ s : ℝ, geometricProfileKernel g h α β (x / (4 * Real.pi)) r s) = _
  calc
    _ = ∫ r : ℝ, (Ioi (0 : ℝ)).indicator (fun r => ∫ s : ℝ, geometricProfileKernel g h α β (x / (4 * Real.pi)) r s) r :=
      (integral_indicator measurableSet_Ioi).symm
    _ = ∫ r : ℝ, ∫ s : ℝ, geometricProfileKernel g h α β (x / (4 * Real.pi)) r s := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro r
      dsimp only
      by_cases hr : 0 < r
      · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      · simp only [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), geometricProfileKernel, hz r hr, zero_mul, smul_zero, integral_zero]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hi ⊢
      exact (integral_prod _ hi).symm

def doubleGeometricKernel (B : SchwartzMap Plane ℂ) (α β x : ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 then
    (1 / (p.1 * Real.sqrt (1 + p.2 ^ 2)) : ℝ) •
      (B !₂[Real.log (2 * Real.pi * p.1),
        Real.log (2 * Real.pi * ((x / (4 * Real.pi)) ^ 2 / (p.1 * (1 + p.2 ^ 2))))] *
        Complex.exp ((2 * Real.pi * Complex.I) *
          (((p.2 * (α * p.1 + β * ((x / (4 * Real.pi)) ^ 2 / (p.1 * (1 + p.2 ^ 2))))) : ℝ) : ℂ)))
  else 0

def doubleGeometricProfile (B : SchwartzMap Plane ℂ) (α β x : ℝ) : ℂ := ∫ p : ℝ × ℝ, doubleGeometricKernel B α β x p

lemma doubleGeometricKernel_fourier (B : SchwartzMap Plane ℂ) (χ ψ : ℝ → ℝ)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    (α β : ℝ) {x : ℝ} (hx : 0 < x) (p : ℝ × ℝ) :
    doubleGeometricKernel B α β x p = ∫ ξ : Plane, (𝓕 B) ξ *
      geometricProfileKernel (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) α β (x / (4 * Real.pi)) p.1 p.2 := by
  by_cases hr : 0 < p.1
  · have ha : 0 < 2 * Real.pi * p.1 := by positivity
    have hb : 0 < 2 * Real.pi * ((x / (4 * Real.pi)) ^ 2 / (p.1 * (1 + p.2 ^ 2))) := by positivity
    have he := physical_fourier_tensor_decomposition B χ ψ hχone hψone ha hb
    rw [doubleGeometricKernel, ite_eq_left hr, he, ← integral_mul_const, ← integral_smul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ξ
    dsimp only
    simp only [geometricProfileKernel, nativeTensorProbe, Complex.real_smul, Complex.star_def]
    ring
  · have hz (ξ : Plane) : nativeTensorProbe χ (ξ 0) p.1 = 0 := by
      unfold nativeTensorProbe positiveProbe
      rw [ite_eq_right (by nlinarith [Real.pi_pos] : ¬0 < 2 * Real.pi * p.1)]
    simp only [doubleGeometricKernel, ite_eq_right hr, geometricProfileKernel, hz, zero_mul, smul_zero, mul_zero, integral_zero]

theorem doubleGeometricProfile_fourier (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ r, χ r ≠ 0 → A ≤ r ∧ r ≤ C) (hsψ : ∀ r, ψ r ≠ 0 → D ≤ r ∧ r ≤ E)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    doubleGeometricProfile B α β x = ∫ ξ : Plane, (𝓕 B) ξ *
      diGeometricProfile (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) α β x := by
  have hi := integrable_geometricTensor B hχ hψ hsχ hsψ α β x
  calc
    _ = ∫ p : ℝ × ℝ, ∫ ξ : Plane, (𝓕 B) ξ *
        geometricProfileKernel (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) α β (x / (4 * Real.pi)) p.1 p.2 := by
      apply integral_congr_ae
      exact Eventually.of_forall (doubleGeometricKernel_fourier B χ ψ hχone hψone α β hx)
    _ = ∫ ξ : Plane, ∫ p : ℝ × ℝ, (𝓕 B) ξ *
        geometricProfileKernel (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) α β (x / (4 * Real.pi)) p.1 p.2 :=
      (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ξ
      dsimp only
      rw [integral_const_mul, diGeometricProfile_integral_pair
        (nativeTensorProbe_continuous hχ hsχ _) (nativeTensorProbe_continuous hψ hsψ _)
        (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
        (fun s hs => nativeTensorProbe_support hsχ _ hs) (fun s hs => nativeTensorProbe_support hsψ _ hs) α β x]

end
end Erdos287.DoubleHeight
