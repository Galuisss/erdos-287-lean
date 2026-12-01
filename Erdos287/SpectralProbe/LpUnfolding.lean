module

public import Erdos287.MaassPoincare.SurfaceL2Lift

/-! Absolute Poincaré unfolding against actual measurable surface L² representatives. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate Pointwise

theorem integrable_and_unfold_of_strip {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {F : UpperHalfPlane → ℂ} (hFm : Measurable F)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    (hstrip : IntegrableOn (fun z => seed n φ z * F z) standardStrip) :
    IntegrableOn (fun z => series N n φ z * F z) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, series N n φ z * F z) =
        ∫ z in standardStrip, seed n φ z * F z := by
  let f : UpperHalfPlane → ℂ := fun z => seed n φ z * F z
  have hperiodic := seed_mul_invariant_infinity n φ F (invariant_effective_of_gamma hF)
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
    exact ((series_continuous hN n hφ hb hcut).measurable.mul hFm).aestronglyMeasurable
  · rw [integral_series_mul n φ F hF _ hterm hsum]
    simp_rw [← cuspRepresentative_smul_set]
    calc
      _ = ∫ z in unfoldedDomain N, f z :=
        (integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole).symm
      _ = _ := (isFundamentalDomain_unfoldedDomain N).setIntegral_eq
        (isFundamentalDomain_standardStrip N) hperiodic

theorem memLp_seed_standardStrip (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    MemLp (seed n φ) 2 (volume.restrict standardStrip) := by
  have hc : IntegrableOn (fun z => ((‖seed n φ z‖ ^ 2 : ℝ) : ℂ)) standardStrip := by
    apply PoincareBound.integrableOn_standardStrip_of_heightSupport
      (Complex.continuous_ofReal.comp ((seed_continuous n hφ).norm.pow 2)) hb
    intro z hz
    have hφnz : φ z.im ≠ 0 := by
      intro h
      exact hz (by simp [seed, h])
    exact hcut z.im hφnz
  have hr : IntegrableOn (fun z => ‖seed n φ z‖ ^ 2) standardStrip := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hc.re
  exact (memLp_two_iff_integrable_sq_norm (seed_continuous n hφ).aestronglyMeasurable).mpr hr

theorem integrable_seed_times_surfaceL2Lift {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => seed n φ z * conj (surfaceL2Lift u z)) standardStrip := by
  have hs : MemLp (seed n φ) 2 (volume.restrict (highStrip b)) :=
    (memLp_seed_standardStrip n hφ hb hcut).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hstar : MemLp (fun z => conj (surfaceL2Lift u z)) 2 (volume.restrict (highStrip b)) :=
    (surfaceL2Lift_memLp_highStrip hN u hb).star
  have hi : IntegrableOn (fun z => seed n φ z * conj (surfaceL2Lift u z)) (highStrip b) := by
    change Integrable (fun z => seed n φ z * conj (surfaceL2Lift u z)) (volume.restrict (highStrip b))
    exact hs.integrable_mul hstar
  apply hi.of_forall_sdiff_eq_zero measurableSet_standardStrip
  intro z hz
  have hφzero : φ z.im = 0 := by
    by_contra h
    exact hz.2 ⟨hz.1, (hcut z.im h).1⟩
  simp only [seed, hφzero, zero_mul]

end

end Erdos287.SpectralProbe
