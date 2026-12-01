module

public import Erdos287.MaassPoincare.EnergySupport
public import Erdos287.PoincareBound.Periodization

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff Pointwise ENNReal

/-- The actual Poincaré Dirichlet pairing is absolutely integrable on the congruence surface and
unfolds exactly to the standard cusp strip. All first derivatives and integrated coset sums are paid
for by local finiteness, compact-height support, and the proved fundamental-domain partition. -/
lemma integrable_and_unfold_dirichletDensity {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (F : smoothL2Domain N) :
    IntegrableOn (dirichletDensity (series N n φ) F.val) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, dirichletDensity (series N n φ) F.val z) =
        ∫ z in standardStrip, dirichletDensity (seed n φ) F.val z := by
  let f := dirichletDensity (seed n φ) F.val
  have hfc : Continuous f :=
    dirichletDensity_continuous (seed_coordinate_contDiffAt n hφ) F.property.2.1
  have hperiodic := dirichletDensity_seed_infinity n hφ F
  have hstrip : IntegrableOn f standardStrip :=
    integrableOn_dirichletDensity_seed_smooth n hφ F.property.2.1 hb hcut
  have hwhole : IntegrableOn f (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (fun z => f (cuspRepresentative q • z)) (congruenceDomain N) := by
    have hp := hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    exact (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖f (cuspRepresentative q • z)‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖f z‖ := by
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖f z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N => ∫ z in congruenceDomain N, ‖f (cuspRepresentative q • z)‖) := by
    simp_rw [hnorm]
    exact (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  have he (z : UpperHalfPlane) : dirichletDensity (series N n φ) F.val z =
      ∑' q : CuspCoset N, f (cuspRepresentative q • z) := by
    rw [dirichletDensity_series hN n hφ hb (fun _ hy => (hcut _ hy).1)]
    exact tsum_congr (fun q => dirichletDensity_term_representative n hφ F q z)
  refine ⟨?_, ?_⟩
  · refine ⟨(dirichletDensity_continuous
      (fun z => series_coordinate_contDiffAt hN n hφ hb (fun _ hy => (hcut _ hy).1) z.im_pos)
      F.property.2.1).aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain N, ‖dirichletDensity (series N n φ) F.val z‖ₑ) < (⊤ : ℝ≥0∞)
    calc
      _ ≤ ∫⁻ z in congruenceDomain N, ∑' q : CuspCoset N, ‖f (cuspRepresentative q • z)‖ₑ := by
        apply lintegral_mono
        intro z
        change ‖dirichletDensity (series N n φ) F.val z‖ₑ ≤
          ∑' q : CuspCoset N, ‖f (cuspRepresentative q • z)‖ₑ
        rw [he]
        exact enorm_tsum_le_tsum_enorm
      _ = ∫⁻ z in standardStrip, ‖f z‖ₑ :=
        PoincareBound.lintegral_periodization _ hfc.measurable.enorm (fun g z => congrArg (fun w : ℂ => ‖w‖ₑ) (hperiodic g z))
      _ < (⊤ : ℝ≥0∞) := hstrip.2
  · simp_rw [he]
    rw [← integral_tsum_of_summable_integral_norm hterm hsum]
    have hchange (q : CuspCoset N) :
        (∫ z in congruenceDomain N, f (cuspRepresentative q • z)) =
          ∫ z in cuspRepresentative q • congruenceDomain N, f z := by
      have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul _) f (congruenceDomain N)
      rw [image_smul] at hh
      exact hh.symm
    simp_rw [hchange]
    rw [← integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole]
    exact (isFundamentalDomain_unfoldedDomain N).setIntegral_eq
      (isFundamentalDomain_standardStrip N) hperiodic

end Erdos287.MaassPoincare
