module

public import Erdos287.HolomorphicPoincare.GaussianSeed

/-! Absolute Petersson unfolding of the genuine Gaussian weight-two cusp-coset sum. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups ModularForm Pointwise

lemma petersson_gaussianSeries_eq_tsum {N : ℕ} (n : ℕ) (ε : ℝ) (f : Forms N 2)
    (z : UpperHalfPlane) :
    petersson 2 (gaussianSeries N n ε) f z =
      ∑' q : CuspCoset N, petersson 2 (gaussianTerm n ε q) f z := by
  simp only [petersson, gaussianSeries, Complex.conj_tsum, ← tsum_mul_right]

theorem petersson_gaussianSeries_unfold {N n : ℕ} [NeZero N] (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (f : Forms N 2) :
    (∫ z in congruenceDomain N, petersson 2 (gaussianSeries N n ε) f z) =
      ∫ z in standardStrip, petersson 2 (gaussianSeed n ε) f z := by
  let H : UpperHalfPlane → ℂ := petersson 2 (gaussianSeed n ε) f
  have hperiodic := petersson_gaussianSeed_invariant_infinity n ε f
  have hstrip : IntegrableOn H standardStrip :=
    integrableOn_petersson_gaussianSeed_standardStrip hn hε f
  have hwhole : IntegrableOn H (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (petersson 2 (gaussianTerm n ε q) f) (congruenceDomain N) := by
    have hp : IntegrableOn H (cuspRepresentative q • congruenceDomain N) :=
      hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    have hh := (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
    have he : petersson 2 (gaussianTerm n ε q) f = H ∘ (cuspRepresentative q • ·) :=
      funext (petersson_gaussianTerm_eq_comp n ε f q)
    rwa [← he] at hh
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖petersson 2 (gaussianTerm n ε q) f z‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖H z‖ := by
    simp_rw [petersson_gaussianTerm_eq_comp]
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖H z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N =>
      ∫ z in congruenceDomain N, ‖petersson 2 (gaussianTerm n ε q) f z‖) := by
    simp_rw [hnorm]
    exact (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  calc
    _ = ∑' q : CuspCoset N,
        ∫ z in congruenceDomain N, petersson 2 (gaussianTerm n ε q) f z := by
      simp_rw [petersson_gaussianSeries_eq_tsum]
      exact (integral_tsum_of_summable_integral_norm hterm hsum).symm
    _ = ∑' q : CuspCoset N, ∫ z in cuspRepresentative q • congruenceDomain N, H z := by
      apply tsum_congr
      intro q
      simp_rw [petersson_gaussianTerm_eq_comp]
      have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul _) H (congruenceDomain N)
      rw [image_smul] at hh
      exact hh.symm
    _ = ∫ z in unfoldedDomain N, H z :=
      (integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole).symm
    _ = _ := (isFundamentalDomain_unfoldedDomain N).setIntegral_eq
      (isFundamentalDomain_standardStrip N) hperiodic

end

end Erdos287.HolomorphicPoincare
