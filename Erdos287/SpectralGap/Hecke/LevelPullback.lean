module

public import Erdos287.SpectralGap.Hecke.Cover
public import Erdos287.SpectralGap.L2CuspPullback

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A finite congruence-cell bound for every genuine nonnegative level-`N` invariant density. -/
theorem invariant_lintegral_level_le_card {N M : ℕ} (hM : 0 < M)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z) :
    (∫⁻ z in congruenceDomain M, F z) ≤
      (Nat.card (CongruenceCoset M) : ℝ≥0∞) * ∫⁻ z in congruenceDomain N, F z := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset M)
  rw [← lintegral_congruenceTrace F hF, ← lintegral_congruenceTrace F hF]
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono
  intro z
  unfold congruenceTrace
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _q : CongruenceCoset M, congruenceTrace N F z :=
      Finset.sum_le_sum (fun q _ => invariant_value_le_congruenceTrace F hinv q.out z)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      rfl

lemma surfaceL2Lift_level_integrable_and_mass_le {N M : ℕ} (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) (congruenceDomain M) ∧
      (∫ z in congruenceDomain M, ‖surfaceL2Lift u z‖ ^ 2) ≤
        (Nat.card (CongruenceCoset M) : ℝ) * ‖u‖ ^ 2 := by
  have hb := invariant_lintegral_level_le_card hM (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2))
    ((surfaceL2Lift_measurable u).norm.pow_const 2).ennreal_ofReal
    (fun h z => congrArg (fun c : ℂ => ENNReal.ofReal (‖c‖ ^ 2)) (surfaceL2Lift_invariant u h z))
  have hNint := (memLp_two_iff_integrable_sq_norm
    (surfaceL2Lift_memLp_fundamentalDomain u).aestronglyMeasurable).mp
      (surfaceL2Lift_memLp_fundamentalDomain u)
  rw [← ofReal_integral_eq_lintegral_ofReal hNint
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), surfaceL2Lift_square_mass] at hb
  have hI : IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) (congruenceDomain M) := by
    refine ⟨((surfaceL2Lift_measurable u).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain M, ‖‖surfaceL2Lift u z‖ ^ 2‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hb.trans_lt
      (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_ne_top.lt_top)
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).mp hb

def levelRep {N M : ℕ} (hNM : N ∣ M) (u : Lp ℂ 2 (quotientArea N)) : CongruenceSurface M → ℂ :=
  fun q => surfaceL2MeasurableRep u (levelCover hNM q)

lemma levelRep_measurable {N M : ℕ} (hNM : N ∣ M) (u : Lp ℂ 2 (quotientArea N)) :
    Measurable (levelRep hNM u) :=
  (surfaceL2MeasurableRep_measurable u).comp (levelCover_measurable hNM)

lemma levelRep_memLp {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) : MemLp (levelRep hNM u) 2 (quotientArea M) := by
  change MemLp (levelRep hNM u) 2 ((volume.restrict (congruenceDomain M)).map (surfaceProjection M))
  apply (memLp_map_measure_iff (levelRep_measurable hNM u).aestronglyMeasurable
    measurable_quotient_mk''.aemeasurable).mpr
  change MemLp (surfaceL2Lift u) 2 (volume.restrict (congruenceDomain M))
  exact (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable u).aestronglyMeasurable).mpr
    (surfaceL2Lift_level_integrable_and_mass_le hM u).1

def levelLpValue {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) : Lp ℂ 2 (quotientArea M) :=
  (levelRep_memLp hNM hM u).toLp (levelRep hNM u)

lemma levelRep_add_ae {N M : ℕ} (hNM : N ∣ M) (u v : Lp ℂ 2 (quotientArea N)) :
    levelRep hNM (u + v) =ᵐ[quotientArea M] levelRep hNM u + levelRep hNM v := by
  change ∀ᵐ q ∂quotientArea M, levelRep hNM (u + v) q = (levelRep hNM u + levelRep hNM v) q
  apply (ae_map_iff (show Measurable (surfaceProjection M) from measurable_quotient_mk'').aemeasurable
    (measurableSet_eq_fun (levelRep_measurable hNM (u + v))
      ((levelRep_measurable hNM u).add (levelRep_measurable hNM v)))).mpr
  exact ae_restrict_of_ae (surfaceL2Lift_add_ae u v)

lemma levelRep_smul_ae {N M : ℕ} (hNM : N ∣ M) (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) :
    levelRep hNM (c • u) =ᵐ[quotientArea M] c • levelRep hNM u := by
  change ∀ᵐ q ∂quotientArea M, levelRep hNM (c • u) q = (c • levelRep hNM u) q
  apply (ae_map_iff (show Measurable (surfaceProjection M) from measurable_quotient_mk'').aemeasurable
    (measurableSet_eq_fun (levelRep_measurable hNM (c • u))
      ((levelRep_measurable hNM u).const_smul c))).mpr
  exact ae_restrict_of_ae (surfaceL2Lift_smul_ae c u)

lemma levelLpValue_add {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u v : Lp ℂ 2 (quotientArea N)) : levelLpValue hNM hM (u + v) =
      levelLpValue hNM hM u + levelLpValue hNM hM v := by
  apply Lp.ext
  filter_upwards [(levelRep_memLp hNM hM (u + v)).coeFn_toLp, (levelRep_memLp hNM hM u).coeFn_toLp,
    (levelRep_memLp hNM hM v).coeFn_toLp, Lp.coeFn_add (levelLpValue hNM hM u) (levelLpValue hNM hM v),
    levelRep_add_ae hNM u v] with q hsum hu hv hadd he
  change levelLpValue hNM hM (u + v) q = _ at hsum
  change levelLpValue hNM hM u q = _ at hu
  change levelLpValue hNM hM v q = _ at hv
  rw [hsum, hadd, Pi.add_apply, hu, hv]
  exact he

lemma levelLpValue_smul {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) : levelLpValue hNM hM (c • u) = c • levelLpValue hNM hM u := by
  apply Lp.ext
  filter_upwards [(levelRep_memLp hNM hM (c • u)).coeFn_toLp, (levelRep_memLp hNM hM u).coeFn_toLp,
    Lp.coeFn_smul c (levelLpValue hNM hM u), levelRep_smul_ae hNM c u] with q hcu hu hsmul he
  change levelLpValue hNM hM (c • u) q = _ at hcu
  change levelLpValue hNM hM u q = _ at hu
  rw [hcu, hsmul, Pi.smul_apply, hu]
  exact he

lemma levelLpValue_norm_sq_le {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖levelLpValue hNM hM u‖ ^ 2 ≤ (Nat.card (CongruenceCoset M) : ℝ) * ‖u‖ ^ 2 := by
  have he : ‖levelLpValue hNM hM u‖ ^ 2 = ∫ z in congruenceDomain M, ‖surfaceL2Lift u z‖ ^ 2 := by
    rw [PoincareBound.l2_norm_sq_eq_integral]
    have hrep : (∫ q : CongruenceSurface M, ‖levelLpValue hNM hM u q‖ ^ 2 ∂quotientArea M) =
        ∫ q : CongruenceSurface M, ‖levelRep hNM u q‖ ^ 2 ∂quotientArea M := by
      apply integral_congr_ae
      filter_upwards [(levelRep_memLp hNM hM u).coeFn_toLp] with q hq
      change levelLpValue hNM hM u q = _ at hq
      rw [hq]
    rw [hrep, quotientArea, integral_map
      (show Measurable (surfaceProjection M) from measurable_quotient_mk'').aemeasurable
      ((levelRep_measurable hNM u).norm.pow_const 2).aestronglyMeasurable]
    rfl
  rw [he]
  exact (surfaceL2Lift_level_integrable_and_mass_le hM u).2

/-- A genuine bounded complex-linear pullback between the original quotient-area Hilbert
spaces along the finite identity degeneracy cover. -/
def levelPullback {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea M) := by
  let C := (Nat.card (CongruenceCoset M) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  exact LinearMap.mkContinuous
    { toFun := levelLpValue hNM hM
      map_add' := levelLpValue_add hNM hM
      map_smul' := levelLpValue_smul hNM hM }
    (Real.sqrt C) (fun u => by
      change ‖levelLpValue hNM hM u‖ ≤ Real.sqrt C * ‖u‖
      have hs := levelLpValue_norm_sq_le hNM hM u
      have hsq := Real.sq_sqrt hC
      have hp : (Real.sqrt C * ‖u‖) ^ 2 = C * ‖u‖ ^ 2 := by rw [mul_pow, hsq]
      nlinarith [norm_nonneg (levelLpValue hNM hM u), mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u)])

end

end Erdos287.SpectralGap.Hecke
