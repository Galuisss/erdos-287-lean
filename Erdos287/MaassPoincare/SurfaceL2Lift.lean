module

public import Erdos287.MaassPoincare.InteriorSmoothL2
public import Erdos287.PoincareBound.Hilbert

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A genuine measurable representative of an actual quotient `L²` vector. -/
def surfaceL2MeasurableRep {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) : CongruenceSurface N → ℂ :=
  (Lp.memLp u).aestronglyMeasurable.mk u

lemma surfaceL2MeasurableRep_measurable {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    Measurable (surfaceL2MeasurableRep u) :=
  (Lp.memLp u).aestronglyMeasurable.measurable_mk

lemma surfaceL2MeasurableRep_ae {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    u =ᵐ[quotientArea N] surfaceL2MeasurableRep u :=
  (Lp.memLp u).aestronglyMeasurable.ae_eq_mk

lemma surfaceL2MeasurableRep_memLp {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    MemLp (surfaceL2MeasurableRep u) 2 (quotientArea N) :=
  (Lp.memLp u).ae_eq (surfaceL2MeasurableRep_ae u)

/-- The actual measurable upper-half-plane lift, with exact congruence invariance. -/
def surfaceL2Lift {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) (z : UpperHalfPlane) : ℂ :=
  surfaceL2MeasurableRep u (surfaceProjection N z)

lemma surfaceProjection_smul {N : ℕ} (h : effectiveGamma0 N) (z : UpperHalfPlane) :
    surfaceProjection N (h • z) = surfaceProjection N z :=
  Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨h, rfl⟩)

lemma surfaceL2Lift_invariant {N : ℕ} (u : Lp ℂ 2 (quotientArea N))
    (h : effectiveGamma0 N) (z : UpperHalfPlane) : surfaceL2Lift u (h • z) = surfaceL2Lift u z := by
  simp only [surfaceL2Lift, surfaceProjection_smul]

lemma surfaceL2Lift_measurable {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) : Measurable (surfaceL2Lift u) :=
  (surfaceL2MeasurableRep_measurable u).comp measurable_quotient_mk''

lemma surfaceL2Lift_memLp_fundamentalDomain {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    MemLp (surfaceL2Lift u) 2 (volume.restrict (congruenceDomain N)) :=
  (surfaceL2MeasurableRep_memLp u).comp_measurePreserving (surfaceProjection_measurePreserving N)

lemma surfaceL2Lift_square_mass {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    (∫ z in congruenceDomain N, ‖surfaceL2Lift u z‖ ^ 2) = ‖u‖ ^ 2 := by
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  rw [PoincareBound.l2_norm_sq_eq_integral (quotientArea N)]
  calc
    _ = ∫ q : CongruenceSurface N, ‖surfaceL2MeasurableRep u q‖ ^ 2 ∂quotientArea N := by
      rw [quotientArea, integral_map hπ.aemeasurable
        ((surfaceL2MeasurableRep_measurable u).norm.pow_const 2).aestronglyMeasurable]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [surfaceL2MeasurableRep_ae u] with q hq
      rw [hq]

/-- The genuine width-one cusp region above a positive height. -/
def highStrip (b : ℝ) : Set UpperHalfPlane := standardStrip ∩ {z | b ≤ z.im}

lemma measurableSet_highStrip (b : ℝ) : MeasurableSet (highStrip b) :=
  measurableSet_standardStrip.inter (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet

/-- Exact local square-integrability control for every actual quotient `L²` vector, obtained from
real cusp-coset packing and the genuine fundamental-domain unfolding. -/
lemma surfaceL2Lift_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * ENNReal.ofReal (‖u‖ ^ 2) := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let f : UpperHalfPlane → ℝ≥0∞ := H.indicator (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2))
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : Measurable f := ((surfaceL2Lift_measurable u).norm.pow_const 2).ennreal_ofReal.indicator hH
  have hper : ∀ (h : effectiveInfinity N) z, f (h • z) = f z := by
    intro h z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
    change (if b ≤ (h • z).im then ENNReal.ofReal (‖surfaceL2Lift u (h • z)‖ ^ 2) else 0) =
      if b ≤ z.im then ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) else 0
    have hh : (h • z).im = z.im := by rw [hk, UpperHalfPlane.vadd_im]
    have hl : surfaceL2Lift u (h • z) = surfaceL2Lift u z := surfaceL2Lift_invariant u h.val z
    rw [hh, hl]
  have hpoint (z : UpperHalfPlane) :
      (∑' q : CuspCoset N, f (cuspRepresentative q • z)) ≤
        ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) := by
    classical
    let Q := (finite_height_ge hN z hb).toFinset
    have heq : (∑' q : CuspCoset N, f (cuspRepresentative q • z)) =
        ∑ q ∈ Q, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) := by
      rw [tsum_eq_sum (s := Q)]
      · apply Finset.sum_congr rfl
        intro q hq
        have hheight : b ≤ (cuspRepresentative q • z).im := by
          rw [PoincareBound.representative_height]
          exact (finite_height_ge hN z hb).mem_toFinset.mp hq
        change H.indicator (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) (cuspRepresentative q • z) = _
        rw [Set.indicator_of_mem (show cuspRepresentative q • z ∈ H from hheight), surfaceL2Lift_invariant]
      · intro q hq
        have hheight : ¬ b ≤ (cuspRepresentative q • z).im := by
          rw [PoincareBound.representative_height]
          exact fun hh => hq ((finite_height_ge hN z hb).mem_toFinset.mpr hh)
        change H.indicator (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) (cuspRepresentative q • z) = 0
        exact Set.indicator_of_notMem (show cuspRepresentative q • z ∉ H from hheight) _
    have hcard : (Q.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
      simpa only [Q, ← Set.ncard_eq_toFinset_card _ (finite_height_ge hN z hb)] using ncard_height_ge_le hN z hb
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul' _ le_rfl
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hs := PoincareBound.lintegral_periodization f hf hper
  have hleft : (∫⁻ z in standardStrip, f z) =
      ∫⁻ z in highStrip b, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) := by
    change (∫⁻ z in standardStrip, H.indicator (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) z) = _
    rw [lintegral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  rw [← hleft, ← hs]
  calc
    _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) := lintegral_mono hpoint
    _ = ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in congruenceDomain N, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (surfaceL2Lift_memLp_fundamentalDomain u).aestronglyMeasurable).mp
          (surfaceL2Lift_memLp_fundamentalDomain u)) (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
        surfaceL2Lift_square_mass]

lemma surfaceL2Lift_integrable_sq_highStrip {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) (highStrip b) := by
  refine ⟨((surfaceL2Lift_measurable u).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  have hf : (∫⁻ z in highStrip b, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) < (⊤ : ℝ≥0∞) :=
    (surfaceL2Lift_lintegral_highStrip_le hN u hb).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  change (∫⁻ z in highStrip b, ‖‖surfaceL2Lift u z‖ ^ 2‖ₑ) < (⊤ : ℝ≥0∞)
  simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hf

/-- Every genuine quotient `L²` vector lifts to actual `L²` on the entire cusp region above each
positive height, without any smoothness or continuity hypothesis. -/
lemma surfaceL2Lift_memLp_highStrip {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    MemLp (surfaceL2Lift u) 2 (volume.restrict (highStrip b)) :=
  (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable u).aestronglyMeasurable).mpr
    (surfaceL2Lift_integrable_sq_highStrip hN u hb)

lemma surfaceL2Lift_highStrip_square_mass_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    (∫ z in highStrip b, ‖surfaceL2Lift u z‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ‖u‖ ^ 2 := by
  have hh := surfaceL2Lift_lintegral_highStrip_le hN u hb
  rw [← ofReal_integral_eq_lintegral_ofReal (surfaceL2Lift_integrable_sq_highStrip hN u hb)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at hh
  have hM : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hM] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (sq_nonneg _))).mp hh

end

end Erdos287.MaassPoincare
