module

public import Erdos287.MaassPoincare.UnfoldedDomain
public import Erdos287.MaassPoincare.SeedIntegrability
public import Erdos287.MaassPoincare.GlobalUnfolding
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set ENNReal
open scoped Pointwise NNReal ENNReal

lemma cuspRepresentative_smul_set {N : ℕ} (q : CuspCoset N) (D : Set UpperHalfPlane) :
    cuspRepresentative q • D = (representative q).val • D := by
  rw [← image_smul, ← image_smul]
  congr 1

lemma term_mul_cuspRepresentative {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    term n φ q z * F z = seed n φ (cuspRepresentative q • z) * F (cuspRepresentative q • z) := by
  rw [cuspRepresentative_smul, term_representative, hF]

lemma integrable_series_mul_of_absolute {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (μ : Measure UpperHalfPlane)
    (hmeas : AEStronglyMeasurable (fun z => series N n φ z * F z) μ)
    (hint : ∀ q : CuspCoset N, Integrable (fun z => term n φ q z * F z) μ)
    (hsum : Summable (fun q : CuspCoset N => ∫ z, ‖term n φ q z * F z‖ ∂μ)) :
    Integrable (fun z => series N n φ z * F z) μ := by
  have hn (q : CuspCoset N) :
      ∫⁻ z, ‖term n φ q z * F z‖ₑ ∂μ = ‖∫ z, ‖term n φ q z * F z‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hint q).norm, coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg (term n φ q z * F z)))]
    simp only [coe_nnnorm]
  have hfinite : (∑' q : CuspCoset N, ∫⁻ z, ‖term n φ q z * F z‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hn]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hsum.abs)
  refine ⟨hmeas, ?_⟩
  change (∫⁻ z, ‖series N n φ z * F z‖ₑ ∂μ) < ∞
  calc
    (∫⁻ z, ‖series N n φ z * F z‖ₑ ∂μ) ≤
        ∫⁻ z, ∑' q : CuspCoset N, ‖term n φ q z * F z‖ₑ ∂μ := by
      apply lintegral_mono
      intro z
      change ‖series N n φ z * F z‖ₑ ≤ ∑' q : CuspCoset N, ‖term n φ q z * F z‖ₑ
      unfold series
      rw [← tsum_mul_right]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' q : CuspCoset N, ∫⁻ z, ‖term n φ q z * F z‖ₑ ∂μ :=
      lintegral_tsum (fun q => (hint q).aestronglyMeasurable.enorm)
    _ < ∞ := hfinite.lt_top

/-- Full fundamental-domain unfolding, including absolute integrability of the actual Poincaré
pairing. Compact positive-height support closes the analytic inputs. -/
lemma integrable_and_unfold_series_mul {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z) :
    IntegrableOn (fun z => series N n φ z * F z) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, series N n φ z * F z) =
        ∫ z in standardStrip, seed n φ z * F z := by
  let f : UpperHalfPlane → ℂ := fun z => seed n φ z * F z
  have hperiodic := seed_mul_invariant_infinity n φ F (invariant_effective_of_gamma hF)
  have hstrip : IntegrableOn f standardStrip := integrableOn_seed_mul_standardStrip n hφ hb hcut hFc
  have hwhole : IntegrableOn f (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (fun z => term n φ q z * F z) (congruenceDomain N) := by
    have hp : IntegrableOn f (cuspRepresentative q • congruenceDomain N) :=
      hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    have hh := (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
    have he : (fun z => term n φ q z * F z) = f ∘ (cuspRepresentative q • ·) :=
      funext (term_mul_cuspRepresentative n φ F hF q)
    rw [he]
    exact hh
  have hsumPieces := (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖term n φ q z * F z‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖f z‖ := by
    simp_rw [term_mul_cuspRepresentative n φ F hF q]
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖f z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N => ∫ z in congruenceDomain N, ‖term n φ q z * F z‖) := by
    simp_rw [hnorm]
    exact hsumPieces
  refine ⟨?_, ?_⟩
  · apply integrable_series_mul_of_absolute n φ F _ _ hterm hsum
    exact ((series_continuous hN n hφ hb (fun y hy => (hcut y hy).1)).mul hFc).aestronglyMeasurable
  · rw [integral_series_mul n φ F hF _ hterm hsum]
    simp_rw [← cuspRepresentative_smul_set]
    calc
      (∑' q : CuspCoset N, ∫ z in cuspRepresentative q • congruenceDomain N, f z) =
          ∫ z in unfoldedDomain N, f z :=
        (integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole).symm
      _ = ∫ z in standardStrip, f z :=
        (isFundamentalDomain_unfoldedDomain N).setIntegral_eq (isFundamentalDomain_standardStrip N) hperiodic

end Erdos287.MaassPoincare
