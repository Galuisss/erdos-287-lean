import Erdos287.DoubleHeight.OrdinaryTensorLimit
import Erdos287.DoubleHeight.GeometricAverages

/-! The genuine ordinary-cusp compact double-height trace, including its actual diagonal. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open scoped Topology FourierTransform ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem nativeDI_ordinary_double_height_trace {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (B : SchwartzMap Plane ℂ) {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ)
    (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {A C D E : ℝ} (hsχ : ∀ x, χ x ≠ 0 → A ≤ x ∧ x ≤ C) (hsψ : ∀ x, ψ x ≠ 0 → D ≤ x ∧ x ≤ E)
    (hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1) (hψone : ∀ x y, B !₂[x, y] ≠ 0 → ψ y = 1) :
    Tendsto (fun j : ℕ => inner ℂ (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ)) (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B)
          (bandRadialCoefficient hN (j : ℝ) n hn))) atTop
      (𝓝 ((if n = m then doubleDiagonal B else 0) +
        ∑ q ∈ activeModuliFinset N (tensorHeight_pos n hn A) (tensorHeight_pos m hm D),
          conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
            ((1 / (q.val : ℝ) : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ)
              (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val)))) := by
  let s := activeModuliFinset N (tensorHeight_pos n hn A) (tensorHeight_pos m hm D)
  let X : Modulus N → ℝ := fun q => 4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val
  have hX (q : Modulus N) : 0 < X q := by
    have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
    exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hn0 hm0)))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q.val))
  let F : Modulus N → Plane → ℂ := fun q ξ => (𝓕 B) ξ *
    diGeometricProfile (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) (n.sign : ℝ) (m.sign : ℝ) (X q)
  have hF (q : Modulus N) : Integrable (F q) :=
    integrable_geometricProfile_fourier B hχ hψ hsχ hsψ _ _ _
  have hterms (q : Modulus N) : Integrable (fun ξ : Plane =>
      conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) • F q ξ)) :=
    ((hF q).smul (1 / (q.val : ℝ) : ℝ)).const_mul _
  have hdiag : Integrable (fun ξ : Plane => (𝓕 B) ξ * (if n = m then tensorDiagonal χ ψ ξ else 0)) := by
    by_cases hnm : n = m
    · simpa only [hnm, ↓reduceIte] using integrable_tensorDiagonal_fourier B hχ hψ hcχ
    · simp only [hnm, ↓reduceIte, mul_zero]
      exact integrable_zero _ _ _
  have hsum := integrable_finsetSum s (fun q _ => hterms q)
  have hpoint (ξ : Plane) : (𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ =
      (𝓕 B) ξ * (if n = m then tensorDiagonal χ ψ ξ else 0) +
        ∑ q ∈ s, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) • F q ξ) := by
    unfold ordinaryTensorGeometricSum
    rw [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    simp only [F, X, Complex.real_smul]
    ring
  have hdiagEq : (∫ ξ : Plane, (𝓕 B) ξ * (if n = m then tensorDiagonal χ ψ ξ else 0)) =
      if n = m then doubleDiagonal B else 0 := by
    by_cases hnm : n = m
    · simpa only [hnm, ↓reduceIte] using (doubleDiagonal_fourier B hχ hψ hcχ hχone hψone).symm
    · simp only [hnm, ↓reduceIte, mul_zero, integral_zero]
  have he : (∫ ξ : Plane, (𝓕 B) ξ * ordinaryTensorGeometricSum hN n m hn hm χ ψ A D ξ) =
      (if n = m then doubleDiagonal B else 0) +
        ∑ q ∈ s, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
          ((1 / (q.val : ℝ) : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (X q)) := by
    calc
      _ = ∫ ξ : Plane, (𝓕 B) ξ * (if n = m then tensorDiagonal χ ψ ξ else 0) +
          ∑ q ∈ s, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) • F q ξ) :=
        integral_congr_ae (Eventually.of_forall hpoint)
      _ = _ := by
        rw [integral_add hdiag hsum, hdiagEq, integral_finsetSum s (fun q _ => hterms q)]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        rw [integral_const_mul, integral_smul]
        congr 2
        exact (doubleGeometricProfile_fourier B hχ hψ hsχ hsψ hχone hψone _ _ (hX q)).symm
  have hs := nativeDI_ordinary_tensor_trace hN n m hn hm B hχ hψ hcχ hcψ hsχ hsψ hχone hψone
  rw [he] at hs
  exact hs

end

end Erdos287.DoubleHeight
