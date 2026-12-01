module

public import Erdos287.MaassPoincare.PeriodizationEnergy.FormClosure
public import Erdos287.MaassPoincare.InteriorPeriodization

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma compact_orbit_terms_hasFiniteSupport {N : ℕ} (hN : 0 < N)
    {F : UpperHalfPlane → ℂ} {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (z : UpperHalfPlane) :
    (fun p : CuspCoset N × ℤ => F (parabolicProduct N p • z)).HasFiniteSupport := by
  apply Set.Finite.of_finite_fibers Prod.fst
  · apply (finite_height_ge hN z hb).subset
    rintro q ⟨⟨q', k⟩, hp, rfl⟩
    change F (parabolicProduct N (q', k) • z) ≠ 0 at hp
    rw [parabolicProduct_smul] at hp
    have hh := (hcut _ hp).1
    rw [UpperHalfPlane.vadd_im, PoincareBound.representative_height] at hh
    exact hh
  · intro q _hq
    have hk := horizontal_terms_hasFiniteSupport F hx (cuspRepresentative q • z)
    apply (hk.image (fun k => (q, k))).subset
    rintro ⟨q', k⟩ ⟨hp, he⟩
    have heq : q' = q := he
    subst q'
    refine ⟨k, ?_, rfl⟩
    change F (parabolicProduct N (q, k) • z) ≠ 0 at hp
    rwa [parabolicProduct_smul] at hp

/-- A smooth seed in a genuine compact coordinate box periodizes by the full original
congruence group, with every orbit sum proved finite at each point. -/
theorem periodization_horizontal_eq_fullOrbit_box {N : ℕ} (hN : 0 < N)
    {F : UpperHalfPlane → ℂ} {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (z : UpperHalfPlane) :
    PoincareBound.periodization N (horizontalPeriodization F) z =
      ∑' h : effectiveGamma0 N, F (h • z) := by
  have hs : Summable (fun p : CuspCoset N × ℤ => F (parabolicProduct N p • z)) :=
    summable_of_hasFiniteSupport (compact_orbit_terms_hasFiniteSupport hN hb hx hcut z)
  calc
    _ = ∑' q : CuspCoset N, ∑' k : ℤ, F (parabolicProduct N (q, k) • z) := by
      unfold PoincareBound.periodization horizontalPeriodization
      simp_rw [parabolicProduct_smul]
    _ = ∑' p : CuspCoset N × ℤ, F (parabolicProduct N p • z) := hs.tsum_prod.symm
    _ = _ := (parabolicProductEquiv N).tsum_eq (fun h : effectiveGamma0 N => F (h • z))

/-- Full orbit periodization of a genuine compact-box smooth upper-half-plane seed in the
original quotient Hilbert space. -/
def compactOrbitSmooth {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) : smoothL2Domain N :=
  PeriodizationEnergy.smoothPeriodization hN (horizontalPeriodization_coordinateSmooth hF hx)
    (horizontalPeriodization_translate F) hb (fun _ hz => horizontalPeriodization_height_support F hcut hz)

lemma compactOrbitSmooth_eq_fullOrbit {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (z : UpperHalfPlane) :
    (compactOrbitSmooth hN hF hb hx hcut).val z = ∑' h : effectiveGamma0 N, F (h • z) :=
  periodization_horizontal_eq_fullOrbit_box hN hb hx hcut z

/-- The full original-group periodization of every genuine compact smooth coordinate seed has
its actual lift in the original completed Friedrichs form, with its exact gradient jet. -/
theorem compactOrbitSmooth_mem_formDomain {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    ∃ (hE : IntegrableOn (PeriodizationEnergy.energy
        (compactOrbitSmooth hN hF hb hx hcut).val) (congruenceDomain N))
      (v : SurfaceFormDomain hN),
      (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N (compactOrbitSmooth hN hF hb hx hcut) ∧
      FormJet.completionJet hN v = FormJet.jet (compactOrbitSmooth hN hF hb hx hcut) hE := by
  obtain ⟨v, hv, hjet, _hnorm⟩ := PeriodizationEnergy.smoothPeriodization_mem_formDomain hN
    (horizontalPeriodization_coordinateSmooth hF hx) hb
    (fun _ hz => horizontalPeriodization_height_support F hcut hz) (horizontalPeriodization_translate F)
  exact ⟨_, v, hv, hjet⟩

end

end Erdos287.SpectralGap
