import Erdos287.KuznetsovRadial.SameSignSourceRadialCutoff
import Erdos287.KuznetsovRadial.SameSignPositiveMultiplier

/-! Genuine finite Fourier-column expansion of the unbounded full-positive DI matrix integral. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- Finite-column sesquilinearity is obtained from actual bounded CFC source cutoffs and their L¹ limits. -/
theorem sameSignPositiveMultiplier_band_columns_eq_sum {N : ℕ} (hN : 0 < N) {U : ℝ}
    (hU : 0 ≤ U) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) :
    spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (fun t => sameSignPositiveMultiplier g (t : ℝ))
      (bandCoefficientVector hN U I a hn0) (bandCoefficientVector hN U J b hm0) =
      ∑ m : I, ∑ n : J, (star (a m) * b n) *
        spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
          (fun t => sameSignPositiveMultiplier g (t : ℝ))
          (bandRadialCoefficient hN U m (hn0 m m.property))
          (bandRadialCoefficient hN U n (hm0 n n.property)) := by
  classical
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let hYp := zero_lt_one.trans_le hY
  let F : spectrum ℝ M → ℂ := fun t => sameSignPositiveMultiplier g (t : ℝ)
  let z := bandCoefficientVector hN U I a hn0
  let z' := bandCoefficientVector hN U J b hm0
  have h₁ := bandCoefficientVector_inverseMoment_positive hN hU I a hn0
  have h₂ := bandCoefficientVector_inverseMoment_positive hN hU J b hm0
  have hpair (u v : Lp ℂ 2 (quotientArea N))
      (hu : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ))
      (hv : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM v, 0 < (t : ℝ)) :
      spectrumMatrixSpectralIntegral M hM
        (fun t => 2 * sameSignVolterraKTransform g hYp (2 * spectralOrder (t : ℝ))) u v =
          -spectrumMatrixSpectralIntegral M hM F u v :=
    (sameSignSource_matrix_eq_negativeDI M hM g hY u v hu hv).trans
      (spectrumMatrixSpectralIntegral_neg M hM F u v)
  let f (R : ℝ) (m : I) (n : J) : ℂ := (star (a m) * b n) *
    inner ℂ (bandRadialCoefficient hN U m (hn0 m m.property))
      (complexContinuousCalculus M hM
        (diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hYp R))
          (bandRadialCoefficient hN U n (hm0 n n.property)))
  have hc := sameSignSource_band_columns_tendsto hN hU g hYp I J a b hn0 hm0
  rw [hpair z z' h₁.2 h₂.2] at hc
  have hs : Tendsto (fun R : ℝ => ∑ m : I, ∑ n : J, f R m n) atTop
      (𝓝 (-∑ m : I, ∑ n : J, (star (a m) * b n) *
        spectrumMatrixSpectralIntegral M hM F
          (bandRadialCoefficient hN U m (hn0 m m.property))
          (bandRadialCoefficient hN U n (hm0 n n.property)))) := by
    have hs' : Tendsto (fun R : ℝ => ∑ m : I, ∑ n : J, f R m n) atTop
        (𝓝 (∑ m : I, ∑ n : J, (star (a m) * b n) *
          (-spectrumMatrixSpectralIntegral M hM F
            (bandRadialCoefficient hN U m (hn0 m m.property))
            (bandRadialCoefficient hN U n (hm0 n n.property))))) := by
      apply tendsto_finsetSum
      intro m hmI
      apply tendsto_finsetSum
      intro n hnJ
      have ht := sameSignSource_cutoff_matrix_tendsto M hM g hYp
        (bandRadialCoefficient hN U m (hn0 m m.property))
        (bandRadialCoefficient hN U n (hm0 n n.property))
        (bandRadialCoefficient_scalar_inverse_moment hN hU _ _)
        (bandRadialCoefficient_scalar_inverse_moment hN hU _ _)
        (bandRadialCoefficient_scalar_positive hN U _ _)
        (bandRadialCoefficient_scalar_positive hN U _ _)
      rw [hpair _ _ (bandRadialCoefficient_scalar_positive hN U _ _)
        (bandRadialCoefficient_scalar_positive hN U _ _)] at ht
      exact ht.const_mul _
    simpa only [mul_neg, Finset.sum_neg_distrib] using hs'
  have he (R : ℝ) : inner ℂ z (complexContinuousCalculus M hM
      (diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hYp R)) z') =
        ∑ m : I, ∑ n : J, f R m n := by
    simp only [z, z', bandCoefficientVector, map_sum, map_smul, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, f]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hmI
    apply Finset.sum_congr rfl
    intro n hnJ
    simp only [starRingEnd_apply]
    ac_rfl
  have hc' : Tendsto (fun R : ℝ => ∑ m : I, ∑ n : J, f R m n) atTop
      (𝓝 (-spectrumMatrixSpectralIntegral M hM F z z')) := by
    change Tendsto (fun R : ℝ => inner ℂ z (complexContinuousCalculus M hM
      (diTestProfile (operatorCoordinate M) (cutoffVolterraSource g hYp R)) z')) atTop
        (𝓝 (-spectrumMatrixSpectralIntegral M hM F z z')) at hc
    simpa only [he] using hc
  exact neg_injective (tendsto_nhds_unique hc' hs)

end

end Erdos287.KuznetsovRadial
