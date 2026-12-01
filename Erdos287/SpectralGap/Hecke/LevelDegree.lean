module

public import Erdos287.SpectralGap.Hecke.LevelEnergy
public import Erdos287.TauCetiPort.Hecke.Trace

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped ENNReal ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

def levelDegree (N M : ℕ) : ℕ := Nat.card (TauCetiPort.Hecke.EffectiveLevelIndex N M)

lemma levelDegree_pos (N M : ℕ) (hM : 0 < M) : 0 < levelDegree N M := by
  letI : NeZero M := ⟨hM.ne'⟩
  exact Nat.card_pos

/-- Exact finite-cover area multiplicity for every genuine level-invariant density. -/
theorem invariant_lintegral_level_eq_degree {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z) :
    (∫⁻ z in congruenceDomain M, F z) =
      (levelDegree N M : ℝ≥0∞) * ∫⁻ z in congruenceDomain N, F z := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (TauCetiPort.Hecke.EffectiveLevelIndex N M)
  rw [← TauCetiPort.Hecke.lintegral_relative_trace hNM F hF
    (fun h z => hinv ⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ z)]
  have he (q : TauCetiPort.Hecke.EffectiveLevelIndex N M) (z : UpperHalfPlane) :
      F ((q.out : effectiveModular)⁻¹ • z) = F z := hinv q.out⁻¹ z
  simp_rw [he]
  simp_rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [lintegral_const_mul' _ _ (by simp)]
  simp only [levelDegree, Nat.card_eq_fintype_card]

theorem invariant_integral_level_eq_degree {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (F : UpperHalfPlane → ℝ) (hF : Measurable F) (hpos : ∀ z, 0 ≤ F z)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (hI : IntegrableOn F (congruenceDomain N)) :
    (∫ z in congruenceDomain M, F z) =
      (levelDegree N M : ℝ) * ∫ z in congruenceDomain N, F z := by
  have hJ := (invariant_integrable_level_and_integral_le hM F hF hpos hinv hI).1
  have he := invariant_lintegral_level_eq_degree hNM hM (fun z => ENNReal.ofReal (F z))
    hF.ennreal_ofReal (fun h z => congrArg ENNReal.ofReal (hinv h z))
  rw [← ofReal_integral_eq_lintegral_ofReal hJ (Filter.Eventually.of_forall hpos),
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hpos),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hpos)
    (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hpos))).mp he

/-- Exact norm scaling of the native original quotient-area level pullback. -/
theorem levelPullback_norm_sq_eq {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖levelPullback hNM hM u‖ ^ 2 = (levelDegree N M : ℝ) * ‖u‖ ^ 2 := by
  rw [← surfaceL2Lift_square_mass (levelPullback hNM hM u)]
  have he : (∫ z in congruenceDomain M, ‖surfaceL2Lift (levelPullback hNM hM u) z‖ ^ 2) =
      ∫ z in congruenceDomain M, ‖surfaceL2Lift u z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM u)] with z hz
    rw [hz]
  rw [he]
  have hI := (memLp_two_iff_integrable_sq_norm
    (surfaceL2Lift_memLp_fundamentalDomain u).aestronglyMeasurable).mp
      (surfaceL2Lift_memLp_fundamentalDomain u)
  rw [invariant_integral_level_eq_degree hNM hM (fun z => ‖surfaceL2Lift u z‖ ^ 2)
    ((surfaceL2Lift_measurable u).norm.pow_const 2) (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (surfaceL2Lift_invariant u h z)) hI,
    surfaceL2Lift_square_mass]

lemma surface_inner_eq_lift_integral {N : ℕ} (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u v = ∫ z in congruenceDomain N, surfaceL2Lift v z * conj (surfaceL2Lift u z) := by
  rw [L2.inner_def]
  have he : (∫ q : CongruenceSurface N, inner ℂ (u q) (v q) ∂quotientArea N) =
      ∫ q : CongruenceSurface N, surfaceL2MeasurableRep v q * conj (surfaceL2MeasurableRep u q)
        ∂quotientArea N := by
    apply integral_congr_ae
    filter_upwards [surfaceL2MeasurableRep_ae u, surfaceL2MeasurableRep_ae v] with q hu hv
    rw [RCLike.inner_apply, hu, hv]
  rw [he, quotientArea]
  have hm : AEStronglyMeasurable (fun q : CongruenceSurface N =>
      surfaceL2MeasurableRep v q * conj (surfaceL2MeasurableRep u q)) (quotientArea N) :=
    ((surfaceL2MeasurableRep_measurable v).mul
      (Complex.continuous_conj.measurable.comp (surfaceL2MeasurableRep_measurable u))).aestronglyMeasurable
  exact integral_map (show Measurable (surfaceProjection N) from measurable_quotient_mk'').aemeasurable hm

/-- Exact Hilbert inner-product scaling along the finite identity degeneracy cover. -/
theorem levelPullback_inner {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (levelPullback hNM hM u) (levelPullback hNM hM v) =
      (levelDegree N M : ℂ) * inner ℂ u v := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (TauCetiPort.Hecke.EffectiveLevelIndex N M)
  rw [surface_inner_eq_lift_integral]
  have he : (∫ z in congruenceDomain M, surfaceL2Lift (levelPullback hNM hM v) z *
      conj (surfaceL2Lift (levelPullback hNM hM u) z)) =
      ∫ z in congruenceDomain M, surfaceL2Lift v z * conj (surfaceL2Lift u z) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM u),
      ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM v)] with z hu hv
    rw [hu, hv]
  rw [he]
  have hU : MemLp (surfaceL2Lift u) 2 (volume.restrict (congruenceDomain M)) :=
    (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable u).aestronglyMeasurable).mpr
      (surfaceL2Lift_level_integrable_and_mass_le hM u).1
  have hV : MemLp (surfaceL2Lift v) 2 (volume.restrict (congruenceDomain M)) :=
    (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable v).aestronglyMeasurable).mpr
      (surfaceL2Lift_level_integrable_and_mass_le hM v).1
  have hi : IntegrableOn (fun z => surfaceL2Lift v z * conj (surfaceL2Lift u z)) (congruenceDomain M) :=
    hV.integrable_mul hU.star
  rw [TauCetiPort.Hecke.integral_relative_trace hNM _ hi
    (fun h z => by
      change surfaceL2Lift v ((⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ : effectiveGamma0 N) • z) *
        conj (surfaceL2Lift u ((⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ : effectiveGamma0 N) • z)) = _
      rw [surfaceL2Lift_invariant v ⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ z,
        surfaceL2Lift_invariant u ⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ z])]
  have ht (q : TauCetiPort.Hecke.EffectiveLevelIndex N M) (z : UpperHalfPlane) :
      surfaceL2Lift v ((q.out : effectiveModular)⁻¹ • z) *
        conj (surfaceL2Lift u ((q.out : effectiveModular)⁻¹ • z)) = surfaceL2Lift v z * conj (surfaceL2Lift u z) := by
    change surfaceL2Lift v (q.out⁻¹ • z) * conj (surfaceL2Lift u (q.out⁻¹ • z)) = _
    rw [surfaceL2Lift_invariant v q.out⁻¹ z, surfaceL2Lift_invariant u q.out⁻¹ z]
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← surface_inner_eq_lift_integral]
  simp only [levelDegree, Nat.card_eq_fintype_card]

end

end Erdos287.SpectralGap.Hecke
