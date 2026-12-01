import Erdos287.DoubleHeight.PoincareUniform
import Erdos287.SpectralProbe.MixedGramIdentity

/-! A bound independent of both Fourier tensor frequency and the genuine spectral-band cutoff. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound KuznetsovRadial SpectralResolution SpectralProbe

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def tensorProbeSquareBudget (N : ℕ) (n : ℤ) (χ : ℝ → ℝ) (A : ℝ) : ℝ :=
  (1 + Real.pi / ((N : ℝ) * ((Real.exp A / (2 * Real.pi)) / (n.natAbs : ℝ)))) * logMass (nativeTensorProbe χ 0)

lemma tensorProbeSquareBudget_nonneg {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n ≠ 0)
    {χ : ℝ → ℝ} (hc : Continuous χ) {A B : ℝ} (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) :
    0 ≤ tensorProbeSquareBudget N n χ A :=
  (sq_nonneg ‖nativeProbeSpectralVector hN 0 n hn (nativeTensorProbe χ 0)‖).trans
    (nativeTensorSpectralVector_uniform_bound hN n hn hc hχ 0 0)

theorem mixed_tensor_product_pairing_bound {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (T : ℝ) (ξ : Plane) :
    ‖inner ℂ (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) T m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (diKTransformProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) T))
          (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)))
        (bandRadialCoefficient (Nat.mul_pos hu hv) T n hn))‖ ≤
      (tensorProbeSquareBudget (u * v) n χ A + tensorProbeSquareBudget (u * v) m ψ D) / 2 := by
  rw [← mixed_nativeProbe_gram_pairing w hu hv]
  have hnB := nativeTensorSpectralVector_uniform_bound (Nat.mul_pos hu hv) n hn hχ hsχ T (ξ 0)
  have hmB := nativeTensorSpectralVector_uniform_bound (Nat.mul_pos hu hv) m hm hψ hsψ T (-ξ 1)
  have hinner := norm_inner_le_norm (𝕜 := ℂ)
    (CuspTransport.unitary w hu (nativeProbeSpectralVector (Nat.mul_pos hu hv) T m hm (nativeTensorProbe ψ (-ξ 1))))
    (nativeProbeSpectralVector (Nat.mul_pos hu hv) T n hn (nativeTensorProbe χ (ξ 0)))
  rw [(CuspTransport.unitary w hu).norm_map] at hinner
  change ‖nativeProbeSpectralVector (Nat.mul_pos hu hv) T n hn (nativeTensorProbe χ (ξ 0))‖ ^ 2 ≤
    tensorProbeSquareBudget (u * v) n χ A at hnB
  change ‖nativeProbeSpectralVector (Nat.mul_pos hu hv) T m hm (nativeTensorProbe ψ (-ξ 1))‖ ^ 2 ≤
    tensorProbeSquareBudget (u * v) m ψ D at hmB
  apply hinner.trans
  nlinarith [sq_nonneg (‖nativeProbeSpectralVector (Nat.mul_pos hu hv) T n hn (nativeTensorProbe χ (ξ 0))‖ -
    ‖nativeProbeSpectralVector (Nat.mul_pos hu hv) T m hm (nativeTensorProbe ψ (-ξ 1))‖)]

end
end Erdos287.DoubleHeight
