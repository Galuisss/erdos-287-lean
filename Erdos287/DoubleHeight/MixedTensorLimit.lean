import Erdos287.DoubleHeight.NativeCalculus
import Erdos287.DoubleHeight.TensorProductBound

/-! The actual spectral-band limit for compact smooth double-height tests at distinct cusps. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe PoincareBound
open scoped Topology FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def tensorHeight (n : ℤ) (A : ℝ) : ℝ := (Real.exp A / (2 * Real.pi)) / (n.natAbs : ℝ)

lemma tensorHeight_pos (n : ℤ) (hn : n ≠ 0) (A : ℝ) : 0 < tensorHeight n A :=
  div_pos (by positivity) (by exact_mod_cast Int.natAbs_pos.mpr hn)

lemma tensorProfile_heightSupport (n : ℤ) (hn : n ≠ 0) {χ : ℝ → ℝ} {A C : ℝ}
    (hsχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ C) (t : ℝ) :
    ∀ y, sqrtProfile (nativeTensorProbe χ t) (n.natAbs : ℝ) y ≠ 0 → tensorHeight n A ≤ y ∧ y ≤ tensorHeight n C :=
  fun y hy => sqrtProfile_heightSupport (by exact_mod_cast Int.natAbs_pos.mpr hn)
    (fun s hs => nativeTensorProbe_support hsχ t hs) hy

def mixedTensorSpectralPair {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (χ ψ : ℝ → ℝ) (T : ℝ) (ξ : Plane) : ℂ :=
  inner ℂ (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm))
    (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (diKTransformProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T))
        (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)))
      (bandRadialCoefficient (Nat.mul_pos hu hv) T n hn))

def mixedTensorGeometricSum {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (χ ψ : ℝ → ℝ) (A D : ℝ) (ξ : Plane) : ℂ :=
  ∑ q ∈ mixedActiveModuliFinset hu hv (tensorHeight_pos n hn A) (tensorHeight_pos m hm D),
    star (mixedKloostermanSum q m n) *
      ((1 / mixedRealModulus q : ℝ) • diGeometricProfile (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1))
        (n.sign : ℝ) (m.sign : ℝ) (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q))

lemma mixedTensorSpectralPair_tendsto {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (ξ : Plane) :
    Tendsto (fun j : ℕ => mixedTensorSpectralPair w (by omega) hv n m hn hm χ ψ (j : ℝ) ξ) atTop
      (𝓝 (mixedTensorGeometricSum (by omega : 0 < u) hv n m hn hm χ ψ A D ξ)) := by
  exact nativeDI_mixed_product_trace w hu hv n m hn hm
    (nativeTensorProbe_continuous hχ hsχ _) (nativeTensorProbe_continuous hψ hsψ _)
    (by positivity : 0 < Real.exp A / (2 * Real.pi)) (by positivity : 0 < Real.exp D / (2 * Real.pi))
    (fun s hs => nativeTensorProbe_support hsχ _ hs) (fun s hs => nativeTensorProbe_support hsψ _ hs)
    (tensorHeight_pos n hn A) (tensorHeight_pos m hm D)
    (tensorProfile_heightSupport n hn hsχ _) (tensorProfile_heightSupport m hm hsψ _)

lemma integrable_mixedTensorSpectralPair {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E) (T : ℝ) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ * mixedTensorSpectralPair w hu hv n m hn hm χ ψ T ξ) := by
  have hi := (operatorPairing (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm))
      (bandRadialCoefficient (Nat.mul_pos hu hv) T n hn)).integrable_comp
    (integrable_doubleLogKProfile_operator (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T) B hχ hψ hcχ hcψ hsχ hsψ)
  convert hi using 1
  funext ξ
  simp only [operatorPairing_apply, map_smul, smul_eq_mul, mixedTensorSpectralPair]

/-- Actual compact double-height tests pass through the genuine mixed-cusp band trace. -/
theorem nativeDI_mixed_tensor_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega) (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) B)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n hn))) atTop
      (𝓝 (∫ ξ : Plane, (𝓕 B) ξ * mixedTensorGeometricSum (by omega : 0 < u) hv n m hn hm χ ψ A D ξ)) := by
  let hu0 : 0 < u := by omega
  let R := (tensorProbeSquareBudget (u * v) n χ A + tensorProbeSquareBudget (u * v) m ψ D) / 2
  have hR : 0 ≤ R := div_nonneg
    (add_nonneg (tensorProbeSquareBudget_nonneg (Nat.mul_pos hu0 hv) n hn hχ hsχ)
      (tensorProbeSquareBudget_nonneg (Nat.mul_pos hu0 hv) m hm hψ hsψ)) (by norm_num)
  have hFi : Integrable (fun ξ : Plane => ‖(𝓕 B) ξ‖ * R) (volume : Measure Plane) := (𝓕 B).integrable.norm.mul_const R
  have hmeas (j : ℕ) := (integrable_mixedTensorSpectralPair w hu0 hv n m hn hm B hχ hψ hcχ hcψ hsχ hsψ (j : ℝ)).aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ ξ : Plane, ‖(𝓕 B) ξ * mixedTensorSpectralPair w hu0 hv n m hn hm χ ψ (j : ℝ) ξ‖ ≤ ‖(𝓕 B) ξ‖ * R := by
    apply Filter.Eventually.of_forall
    intro ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (mixed_tensor_product_pairing_bound w hu0 hv n m hn hm hχ hψ hsχ hsψ _ ξ) (norm_nonneg _)
  have hlim : ∀ᵐ ξ : Plane, Tendsto (fun j : ℕ => (𝓕 B) ξ * mixedTensorSpectralPair w hu0 hv n m hn hm χ ψ (j : ℝ) ξ) atTop
      (𝓝 ((𝓕 B) ξ * mixedTensorGeometricSum hu0 hv n m hn hm χ ψ A D ξ)) := by
    exact Filter.Eventually.of_forall (fun ξ => tendsto_const_nhds.mul (mixedTensorSpectralPair_tendsto w hu hv n m hn hm hχ hψ hsχ hsψ ξ))
  have hdc := tendsto_integral_of_dominated_convergence (fun ξ : Plane => ‖(𝓕 B) ξ‖ * R) hmeas hFi hbound hlim
  have he (j : ℕ) : inner ℂ
      (CuspTransport.unitary w hu0 (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ)) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) B)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n hn)) =
      ∫ ξ : Plane, (𝓕 B) ξ * mixedTensorSpectralPair w hu0 hv n m hn hm χ ψ (j : ℝ) ξ :=
    doubleLogKProfile_pairing_fourier _ _ B hχ hψ hcχ hcψ hsχ hsψ hχone hψone _ _
  simp_rw [← he] at hdc
  exact hdc

end
end Erdos287.DoubleHeight
