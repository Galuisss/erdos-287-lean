module

public import Erdos287.MaassPoincare.StripEnergyDensity
public import Erdos287.MaassPoincare.InteriorPeriodization

@[expose] public section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

lemma locallyFinite_terms {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) :
    LocallyFinite (fun q : CuspCoset N => Function.support (fun z => F (cuspRepresentative q • z))) := by
  apply (locallyFinite_height_ge hN hb).subset
  intro q z hz
  change b ≤ height q z
  rw [← PoincareBound.representative_height]
  exact hcut _ hz

/-- Full first-derivative interchange for every genuine smooth compact-height periodic seed. -/
lemma coordinateDerivative_periodization {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (z : UpperHalfPlane) :
    coordinateDerivative (PoincareBound.periodization N F) z =
      ∑' q : CuspCoset N, coordinateDerivative (fun t => F (cuspRepresentative q • t)) z := by
  classical
  obtain ⟨s, hs⟩ := (locallyFinite_terms hN hb hcut).exists_finset_support z
  have he : PoincareBound.periodization N F =ᶠ[𝓝 z]
      (fun t => ∑ q ∈ s, F (cuspRepresentative q • t)) := by
    filter_upwards [hs] with t ht
    apply tsum_eq_sum
    intro q hq
    by_contra hn
    exact hq (ht hn)
  have hzero (q : CuspCoset N) (hq : q ∉ s) : coordinateDerivative (fun t => F (cuspRepresentative q • t)) z = 0 := by
    have hz : (fun t => F (cuspRepresentative q • t)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hs] with t ht
      by_contra hn
      exact hq (ht hn)
    rw [coordinateDerivative_congr_nhds hz, coordinateDerivative_zero]
  rw [coordinateDerivative_congr_nhds he,
    coordinateDerivative_finset_sum s _ z (fun q _ => ?_)]
  · exact (tsum_eq_sum hzero).symm
  · have hh := hF.mobius (representative q).val z
    simpa only [cuspRepresentative_smul] using hh.differentiableAt (by simp)

lemma coordinateDerivative_term_eq_zero_of_height_lt {N : ℕ} {F : UpperHalfPlane → ℂ}
    {b : ℝ} (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (q : CuspCoset N) (z : UpperHalfPlane)
    (hz : height q z < b) : coordinateDerivative (fun t => F (cuspRepresentative q • t)) z = 0 := by
  have hcont : Continuous (fun t : UpperHalfPlane => (cuspRepresentative q • t).im) :=
    UpperHalfPlane.continuous_im.comp (continuous_const_smul _)
  have he : (fun t => F (cuspRepresentative q • t)) =ᶠ[𝓝 z] 0 := by
    have hz' : (cuspRepresentative q • z).im < b := by rwa [PoincareBound.representative_height]
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hz'] with t ht
    change F (cuspRepresentative q • t) = 0
    by_contra hn
    exact (not_le_of_gt ht) (hcut _ hn)
  rw [coordinateDerivative_congr_nhds he, coordinateDerivative_zero]

lemma dirichletDensity_term {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (q : CuspCoset N) (z : UpperHalfPlane) :
    dirichletDensity (fun t => F (cuspRepresentative q • t))
      (fun t => F (cuspRepresentative q • t)) z = dirichletDensity F F (cuspRepresentative q • z) := by
  simp only [cuspRepresentative_smul]
  exact dirichletDensity_mobius (representative q).val z
    ((hF _).differentiableAt (by simp)) ((hF _).differentiableAt (by simp))

lemma norm_sum_sq_le_card_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := by
      have hn := norm_sum_le s f
      have hnonneg : 0 ≤ ∑ i ∈ s, ‖f i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      nlinarith [norm_nonneg (∑ i ∈ s, f i)]
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

end

end Erdos287.MaassPoincare.PeriodizationEnergy
