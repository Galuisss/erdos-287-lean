import Erdos287.DoubleHeight.MixedTensorLimit
import Erdos287.DoubleHeight.OrdinaryDiagonal

/-! The actual ordinary-cusp spectral-band trace for compact double-height kernels. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe PoincareBound
open scoped Topology FourierTransform ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def ordinaryTensorSpectralPair {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (χ ψ : ℝ → ℝ) (T : ℝ) (ξ : Plane) : ℂ :=
  inner ℂ (bandRadialCoefficient hN T m hm)
    (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (diKTransformProfile (operatorCoordinate (bandLaplacian hN T))
        (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1))) (bandRadialCoefficient hN T n hn))

def ordinaryTensorGeometricSum {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (χ ψ : ℝ → ℝ) (A D : ℝ) (ξ : Plane) : ℂ :=
  (if n = m then tensorDiagonal χ ψ ξ else 0) +
    ∑ q ∈ activeModuliFinset N (tensorHeight_pos n hn A) (tensorHeight_pos m hm D),
      conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
        ((1 / (q.val : ℝ) : ℝ) • diGeometricProfile (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1))
          (n.sign : ℝ) (m.sign : ℝ) (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val))

lemma ordinaryTensorSpectralPair_eq_gram {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (χ ψ : ℝ → ℝ) (T : ℝ) (ξ : Plane) :
    ordinaryTensorSpectralPair hN n m hn hm χ ψ T ξ =
      inner ℂ (nativeProbeSpectralVector hN T m hm (nativeTensorProbe ψ (-ξ 1)))
        (nativeProbeSpectralVector hN T n hn (nativeTensorProbe χ (ξ 0))) := by
  exact (complexContinuousCalculus_gram (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) (nativeTensorProbe χ (ξ 0)))
    (nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) (nativeTensorProbe ψ (-ξ 1))) _ _).symm

lemma ordinaryTensorSpectralPair_tendsto {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (ξ : Plane) :
    Tendsto (fun j : ℕ => ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ) atTop
      (𝓝 (ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ)) := by
  have hh := nativeK_scaled_gram_diGeometric hN n m hn hm
    (nativeTensorProbe_continuous hχ hsχ (ξ 0)) (nativeTensorProbe_continuous hψ hsψ (-ξ 1))
    (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
    (fun s hs => nativeTensorProbe_support hsχ (ξ 0) hs) (fun s hs => nativeTensorProbe_support hsψ (-ξ 1) hs)
    (tensorHeight_pos n hn A) (tensorHeight_pos m hm D)
    (tensorProfile_heightSupport n hn hsχ (ξ 0)) (tensorProfile_heightSupport m hm hsψ (-ξ 1))
  simpa only [ordinaryTensorSpectralPair_eq_gram, ordinaryTensorGeometricSum, tensorDiagonal, Complex.star_def] using hh

lemma ordinary_tensor_product_pairing_bound {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (T : ℝ) (ξ : Plane) :
    ‖ordinaryTensorSpectralPair hN n m hn hm χ ψ T ξ‖ ≤
      (tensorProbeSquareBudget N n χ A + tensorProbeSquareBudget N m ψ D) / 2 := by
  rw [ordinaryTensorSpectralPair_eq_gram]
  have hnB := nativeTensorSpectralVector_uniform_bound hN n hn hχ hsχ T (ξ 0)
  have hmB := nativeTensorSpectralVector_uniform_bound hN m hm hψ hsψ T (-ξ 1)
  have hinner := norm_inner_le_norm (𝕜 := ℂ)
    (nativeProbeSpectralVector hN T m hm (nativeTensorProbe ψ (-ξ 1)))
    (nativeProbeSpectralVector hN T n hn (nativeTensorProbe χ (ξ 0)))
  change ‖nativeProbeSpectralVector hN T n hn (nativeTensorProbe χ (ξ 0))‖ ^ 2 ≤ tensorProbeSquareBudget N n χ A at hnB
  change ‖nativeProbeSpectralVector hN T m hm (nativeTensorProbe ψ (-ξ 1))‖ ^ 2 ≤ tensorProbeSquareBudget N m ψ D at hmB
  apply hinner.trans
  nlinarith [sq_nonneg (‖nativeProbeSpectralVector hN T n hn (nativeTensorProbe χ (ξ 0))‖ -
    ‖nativeProbeSpectralVector hN T m hm (nativeTensorProbe ψ (-ξ 1))‖)]

lemma integrable_ordinaryTensorSpectralPair {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E) (T : ℝ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ T ξ) := by
  have hi := (operatorPairing (bandRadialCoefficient hN T m hm) (bandRadialCoefficient hN T n hn)).integrable_comp
    (integrable_doubleLogKProfile_operator (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      B hχ hψ hcχ hcψ hsχ hsψ)
  convert hi using 1
  funext ξ
  simp only [operatorPairing_apply, map_smul, smul_eq_mul, ordinaryTensorSpectralPair]

theorem nativeDI_ordinary_tensor_trace {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    Tendsto (fun j : ℕ => inner ℂ (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B)
          (bandRadialCoefficient hN (j : ℝ) n hn))) atTop
      (𝓝 (∫ ξ : Plane, (𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ)) := by
  let R := (tensorProbeSquareBudget N n χ A + tensorProbeSquareBudget N m ψ D) / 2
  have hR : 0 ≤ R := div_nonneg
    (add_nonneg (tensorProbeSquareBudget_nonneg hN n hn hχ hsχ)
      (tensorProbeSquareBudget_nonneg hN m hm hψ hsψ)) (by norm_num)
  have hFi : Integrable (fun ξ : Plane => ‖(𝓕 B) ξ‖ * R) := (𝓕 B).integrable.norm.mul_const R
  have hmeas (j : ℕ) := (integrable_ordinaryTensorSpectralPair hN n m hn hm B hχ hψ hcχ hcψ hsχ hsψ (j : ℝ)).aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ ξ : Plane, ‖(𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ‖ ≤ ‖(𝓕 B) ξ‖ * R := by
    apply Eventually.of_forall
    intro ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ordinary_tensor_product_pairing_bound hN n m hn hm hχ hψ hsχ hsψ _ ξ) (norm_nonneg _)
  have hlim : ∀ᵐ ξ : Plane, Tendsto (fun j : ℕ => (𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ) atTop
      (𝓝 ((𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ)) :=
    Eventually.of_forall (fun ξ => tendsto_const_nhds.mul (ordinaryTensorSpectralPair_tendsto hN n m hn hm hχ hψ hsχ hsψ ξ))
  have hdc := tendsto_integral_of_dominated_convergence (fun ξ : Plane => ‖(𝓕 B) ξ‖ * R) hmeas hFi hbound hlim
  have he (j : ℕ) : inner ℂ (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B) (bandRadialCoefficient hN (j : ℝ) n hn)) =
      ∫ ξ : Plane, (𝓕 B) ξ * ordinaryTensorSpectralPair hN n m hn hm χ ψ (j : ℝ) ξ :=
    doubleLogKProfile_pairing_fourier _ _ B hχ hψ hcχ hcψ hsχ hsψ hχone hψone _ _
  simp_rw [← he] at hdc
  exact hdc

end

end Erdos287.DoubleHeight
