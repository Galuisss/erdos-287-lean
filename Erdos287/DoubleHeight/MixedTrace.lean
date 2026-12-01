import Erdos287.DoubleHeight.MixedTensorLimit
import Erdos287.DoubleHeight.GeometricAverages

/-! The genuine mixed-cusp trace for a compact smooth double-height kernel, in direct geometry. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
open scoped Topology FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem nativeDI_mixed_double_height_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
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
      (𝓝 (∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv (tensorHeight_pos n hn A) (tensorHeight_pos m hm D),
        star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • doubleGeometricProfile B
          (n.sign : ℝ) (m.sign : ℝ) (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q)))) := by
  let hu0 : 0 < u := by omega
  let s := mixedActiveModuliFinset hu0 hv (tensorHeight_pos n hn A) (tensorHeight_pos m hm D)
  let X : MixedModulus u v → ℝ := fun q => 4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q
  have hX (q : MixedModulus u v) : 0 < X q := by
    have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
    have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
    exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hn0 hm0)))
      (lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le hu0 q))
  let F : MixedModulus u v → Plane → ℂ := fun q ξ => (𝓕 B) ξ *
    diGeometricProfile (nativeTensorProbe χ (ξ 0)) (nativeTensorProbe ψ (-ξ 1)) (n.sign : ℝ) (m.sign : ℝ) (X q)
  have hF (q : MixedModulus u v) : Integrable (F q) :=
    integrable_geometricProfile_fourier B hχ hψ hsχ hsψ _ _ _
  have hterms (q : MixedModulus u v) : Integrable (fun ξ : Plane =>
      star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • F q ξ)) :=
    ((hF q).smul (1 / mixedRealModulus q : ℝ)).const_mul _
  have hpoint (ξ : Plane) : (𝓕 B) ξ * mixedTensorGeometricSum hu0 hv n m hn hm χ ψ A D ξ =
      ∑ q ∈ s, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • F q ξ) := by
    unfold mixedTensorGeometricSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [F, X, Complex.real_smul]
    ring
  have he : (∫ ξ : Plane, (𝓕 B) ξ * mixedTensorGeometricSum hu0 hv n m hn hm χ ψ A D ξ) =
      ∑ q ∈ s, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
        doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (X q)) := by
    calc
      _ = ∫ ξ : Plane, ∑ q ∈ s, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • F q ξ) :=
        integral_congr_ae (Eventually.of_forall hpoint)
      _ = ∑ q ∈ s, ∫ ξ : Plane, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • F q ξ) :=
        integral_finsetSum s (fun q _ => hterms q)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [integral_const_mul, integral_smul]
        congr 2
        exact (doubleGeometricProfile_fourier B hχ hψ hsχ hsψ hχone hψone _ _ (hX q)).symm
  have hs := nativeDI_mixed_tensor_trace w hu hv n m hn hm B hχ hψ hcχ hcψ hsχ hsψ hχone hψone
  rw [he] at hs
  exact hs

end
end Erdos287.DoubleHeight
