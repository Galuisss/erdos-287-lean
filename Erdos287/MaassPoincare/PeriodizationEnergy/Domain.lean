module

public import Erdos287.MaassPoincare.PeriodizationEnergy.Integral
public import Erdos287.MaassPoincare.PeriodizationDifference

@[expose] public section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set
open scoped ContDiff MatrixGroups ENNReal

noncomputable section

lemma periodic_eq_of_cosetRow_eq {F : UpperHalfPlane → ℂ}
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {g h : SL(2, ℤ)} (he : cosetRow g = cosetRow h) (z : UpperHalfPlane) :
    F (g • z) = F (h • z) := by
  obtain ⟨k, hk⟩ := exists_translation_of_cosetRow_eq he
  rw [hk, hper]

/-- A general periodic seed is genuinely a function of the actual cusp-infinity left coset. -/
def periodicTerm {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (q : CuspCoset N) (z : UpperHalfPlane) : ℂ :=
  Quotient.lift (fun g : CongruenceSubgroup.Gamma0 N => F (g.val • z))
    (fun _g _h he => periodic_eq_of_cosetRow_eq hper he z) q

lemma periodicTerm_eq {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (q : CuspCoset N) (z : UpperHalfPlane) :
    periodicTerm hper q z = F (cuspRepresentative q • z) := by
  rw [cuspRepresentative_smul]
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

lemma periodization_invariant_gamma {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    (a : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    PoincareBound.periodization N F (a.val • z) = PoincareBound.periodization N F z := by
  have he (q : CuspCoset N) : periodicTerm hper q (a.val • z) = periodicTerm hper (rightEquiv a q) z := by
    induction q using Quotient.inductionOn with | h g =>
      change F (g.val • (a.val • z)) = F ((g * a).val • z)
      rw [← mul_smul]
      rfl
  unfold PoincareBound.periodization
  simp_rw [← periodicTerm_eq hper, he]
  exact (rightEquiv a).tsum_eq _

lemma periodization_memLp {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    MemLp (PoincareBound.periodization N F) 2 (volume.restrict (congruenceDomain N)) := by
  have hPs := periodization_coordinateSmooth hN hF hb (fun z hz => (hcut z hz).1)
  apply (memLp_two_iff_integrable_sq_norm hPs.continuous.measurable.aestronglyMeasurable).mpr
  refine ⟨(hPs.continuous.norm.pow 2).measurable.aestronglyMeasurable, ?_⟩
  have hsource : IntegrableOn (fun z => ‖F z‖ ^ 2) standardStrip := by
    have hc : IntegrableOn (fun z => ((‖F z‖ ^ 2 : ℝ) : ℂ)) standardStrip := by
      apply integrableOn_standardStrip_of_height_support
        (Complex.continuous_ofReal.comp (hF.continuous.norm.pow 2)) hb
      intro z hz
      apply hcut z
      intro h
      apply hz
      change ((‖F z‖ ^ 2 : ℝ) : ℂ) = 0
      simp only [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero]
    apply hc.re.congr
    filter_upwards [] with z
    exact Complex.ofReal_re _
  have hbnd := PoincareBound.periodization_lintegral_sq_le hN hF.continuous.measurable
    (fun g z => by
      obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
      rw [hk, hper]) hb (fun z hz => (hcut z hz).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hsource
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at hbnd
  have hfin := hbnd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  change (∫⁻ z in congruenceDomain N, ‖‖PoincareBound.periodization N F z‖ ^ 2‖ₑ) < ⊤
  simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hfin

/-- General genuine smooth compact-height periodization as a true smooth quotient `L²` vector. -/
def smoothPeriodization {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) : smoothL2Domain N :=
  ⟨PoincareBound.periodization N F,
    invariant_effective_of_gamma (periodization_invariant_gamma hper),
    periodization_coordinateSmooth hN hF hb (fun z hz => (hcut z hz).1),
    periodization_memLp hN hF hper hb hcut⟩

lemma smoothPeriodization_finite_energy {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    IntegrableOn (energy (smoothPeriodization hN hF hper hb hcut).val) (congruenceDomain N) :=
  (energy_periodization_integrable_and_integral_le hN hF hper hb hcut).1

end

end Erdos287.MaassPoincare.PeriodizationEnergy
