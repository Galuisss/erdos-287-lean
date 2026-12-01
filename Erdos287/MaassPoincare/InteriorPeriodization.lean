module

public import Erdos287.MaassPoincare.InteriorSeed
public import Erdos287.MaassPoincare.ParabolicDecomposition
public import Erdos287.PoincareBound.Periodization

@[expose] public section

namespace Erdos287.MaassPoincare

open Set
open scoped ContDiff Topology

lemma fullOrbit_support_subsingleton {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hcut : ∀ z, f z ≠ 0 → z ∈ congruenceDomain N) (z : UpperHalfPlane) :
    (Function.support (fun h : effectiveGamma0 N => f (h • z))).Subsingleton := by
  intro h hh k hk
  have hhD := hcut (h • z) hh
  have hkD := hcut (k • z) hk
  have he := congruenceDomain_unique (h * k⁻¹) (k • z) hkD
    (by simpa only [mul_smul, inv_smul_smul] using hhD)
  have hm := congrArg (fun g : effectiveGamma0 N => g * k) he
  simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using hm

lemma periodization_horizontal_eq_fullOrbit {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hcut : ∀ z, f z ≠ 0 → z ∈ congruenceDomain N) (z : UpperHalfPlane) :
    PoincareBound.periodization N (horizontalPeriodization f) z =
      ∑' h : effectiveGamma0 N, f (h • z) := by
  have hsub := fullOrbit_support_subsingleton f hcut z
  have hp : (Function.support (fun p : CuspCoset N × ℤ => f (parabolicProduct N p • z))).Subsingleton := by
    intro p hp q hq
    exact parabolicProduct_injective N (hsub hp hq)
  have hs : Summable (fun p : CuspCoset N × ℤ => f (parabolicProduct N p • z)) :=
    summable_of_hasFiniteSupport hp.finite
  calc
    PoincareBound.periodization N (horizontalPeriodization f) z =
        ∑' q : CuspCoset N, ∑' k : ℤ, f (parabolicProduct N (q, k) • z) := by
      unfold PoincareBound.periodization horizontalPeriodization
      simp_rw [parabolicProduct_smul]
    _ = ∑' p : CuspCoset N × ℤ, f (parabolicProduct N p • z) := hs.tsum_prod.symm
    _ = _ := (parabolicProductEquiv N).tsum_eq (fun h => f (h • z))

/-- Periodizing a genuine fundamental-domain interior function recovers that same function exactly
on the fundamental domain. The effective action and its full parabolic decomposition are used. -/
lemma periodization_horizontal_eq_on_fundamentalDomain {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hcut : ∀ z, f z ≠ 0 → z ∈ congruenceDomain N) {z : UpperHalfPlane} (hz : z ∈ congruenceDomain N) :
    PoincareBound.periodization N (horizontalPeriodization f) z = f z := by
  rw [periodization_horizontal_eq_fullOrbit f hcut z]
  rw [tsum_eq_single (1 : effectiveGamma0 N)]
  · simp only [one_smul]
  · intro h hh
    by_contra hn
    exact hh (congruenceDomain_unique h z hz (hcut (h • z) hn))

lemma periodization_horizontal_invariant {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hcut : ∀ z, f z ≠ 0 → z ∈ congruenceDomain N)
    (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    PoincareBound.periodization N (horizontalPeriodization f) (g • z) =
      PoincareBound.periodization N (horizontalPeriodization f) z := by
  rw [periodization_horizontal_eq_fullOrbit f hcut, periodization_horizontal_eq_fullOrbit f hcut]
  convert (Equiv.mulRight g).tsum_eq (fun h : effectiveGamma0 N => f (h • z)) using 1
  simp only [Equiv.coe_mulRight, mul_smul]

/-- Coordinate smoothness of the actual cusp periodization of any smooth positive-height seed. -/
lemma periodization_coordinateSmooth {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) :
    CoordinateSmooth (PoincareBound.periodization N F) := by
  classical
  have hlocal : LocallyFinite (fun q : CuspCoset N => Function.support (fun z => F (cuspRepresentative q • z))) := by
    apply (locallyFinite_height_ge hN hb).subset
    intro q z hz
    change b ≤ height q z
    rw [← PoincareBound.representative_height]
    exact hcut _ hz
  intro z
  obtain ⟨s, hs⟩ := hlocal.exists_finset_support z
  have he : PoincareBound.periodization N F =ᶠ[𝓝 z]
      (fun w => ∑ q ∈ s, F (cuspRepresentative q • w)) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro q hq
    by_contra hn
    exact hq (hw hn)
  have hc : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    have hh := (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) z.im_pos).continuousAt
    change Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
      (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) at hh
    simpa only [UpperHalfPlane.ofComplex_apply] using hh
  apply (ContDiffAt.sum (s := s) (fun q _ => ?_)).congr_of_eventuallyEq (he.comp_tendsto hc)
  have hh := hF.mobius (representative q).val z
  simpa only [cuspRepresentative_smul] using hh

lemma interiorPeriodization_properties {N : ℕ} (hN : 0 < N) {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ complexCongruenceDomain N) :
    CoordinateSmooth (PoincareBound.periodization N (interiorPeriodicSeed g)) ∧
      (∀ (h : effectiveGamma0 N) z,
        PoincareBound.periodization N (interiorPeriodicSeed g) (h • z) =
          PoincareBound.periodization N (interiorPeriodicSeed g) z) ∧
      ∀ z ∈ congruenceDomain N,
        PoincareBound.periodization N (interiorPeriodicSeed g) z = g (z : ℂ) := by
  obtain ⟨hsm, _, _, b, B, hb, hcut⟩ := interiorPeriodicSeed_properties hgc hg hgs
  have hD : ∀ z : UpperHalfPlane, g (z : ℂ) ≠ 0 → z ∈ congruenceDomain N := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hgs (subset_tsupport g hz)
    have hh : w = z := UpperHalfPlane.ext he
    rwa [hh] at hw
  exact ⟨periodization_coordinateSmooth hN hsm hb (fun z hz => (hcut z hz).1),
    periodization_horizontal_invariant _ hD,
    fun z hz => periodization_horizontal_eq_on_fundamentalDomain _ hD hz⟩

end Erdos287.MaassPoincare
