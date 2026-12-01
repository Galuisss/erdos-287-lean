module

public import Erdos287.MaassPoincare.CuspInfinityResolvent
public import Erdos287.KuznetsovRadial.SpectralPackets
public import Erdos287.SpectralGap.BorelScale

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare SpectralResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false
lemma surfaceBorelCalculus_real_scale {N : ℕ} (hN : 0 < N)
    (f g : BoundedBorelFunction ℝ) (c : ℝ) (hfg : ∀ r, g r = c * f r)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceBorelCalculus hN g u = (c : ℂ) • surfaceBorelCalculus hN f u := by
  exact boundedBorelCalculus_real_scale _ _ _ _ c
    (fun t => hfg (operatorParameter t)) u

/-- The first spectral moment of the genuine singleton packet. -/
def atomMoment (r : ℝ) : BoundedBorelFunction ℝ where
  toFun := ({r} : Set ℝ).indicator (fun _ => r)
  measurable := measurable_const.indicator (measurableSet_singleton r)
  bound := Real.nnabs r
  norm_le t := by
    by_cases ht : t = r <;> simp [Set.indicator, ht]

lemma atomMoment_eq (r t : ℝ) :
    atomMoment r t = t * BoundedBorelFunction.indicator {r} (measurableSet_singleton r) t := by
  by_cases ht : t = r <;> simp [atomMoment, BoundedBorelFunction.indicator, Set.indicator, ht]

/-- Every singleton of the original surface PVM belongs to the actual unbounded domain and is
an eigenvector there. -/
theorem surfaceSpectralProjection_singleton_graph {N : ℕ} (hN : 0 < N) (r : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceSpectralProjection hN {r} (measurableSet_singleton r) u,
      (r : ℂ) • surfaceSpectralProjection hN {r} (measurableSet_singleton r) u) ∈
        (surfaceLaplacian hN).graph := by
  have hgraph := KuznetsovRadial.surface_packet_graph hN
    (.indicator {r} (measurableSet_singleton r)) (atomMoment r) (atomMoment_eq r) u
  have hmoment : surfaceBorelCalculus hN (atomMoment r) u =
      (r : ℂ) • surfaceBorelCalculus hN (.indicator {r} (measurableSet_singleton r)) u := by
    apply surfaceBorelCalculus_real_scale hN _ _ r _ u
    intro t
    by_cases ht : t = r <;> simp [atomMoment, BoundedBorelFunction.indicator, Set.indicator, ht]
  rw [hmoment] at hgraph
  exact hgraph

def surfaceAtom {N : ℕ} (hN : 0 < N) (r : ℝ) (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceLaplacian hN).domain :=
  ⟨surfaceSpectralProjection hN {r} (measurableSet_singleton r) u,
    LinearPMap.mem_domain_of_mem_graph (surfaceSpectralProjection_singleton_graph hN r u)⟩

lemma surfaceAtom_eigen {N : ℕ} (hN : 0 < N) (r : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceLaplacian hN (surfaceAtom hN r u) = (r : ℂ) • (surfaceAtom hN r u).val :=
  ((LinearPMap.image_iff (surfaceAtom hN r u).property).mpr
    (surfaceSpectralProjection_singleton_graph hN r u)).symm

lemma surfaceAtom_ne_zero_of_mass_ne_zero {N : ℕ} (hN : 0 < N) (r : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) (hm : surfaceSpectralMeasure hN u {r} ≠ 0) :
    (surfaceAtom hN r u).val ≠ 0 := by
  intro hz
  have hp := surfaceSpectralProjection_inner hN {r} (measurableSet_singleton r) u
  change inner ℂ u (surfaceAtom hN r u).val = _ at hp
  rw [hz, inner_zero_right] at hp
  have hreal : (surfaceSpectralMeasure hN u).real {r} = 0 :=
    Complex.ofReal_injective hp.symm
  exact hm ((ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _))

lemma surfaceSpectralProjection_mem_cuspInfinitySpace {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N))
    (hu : u ∈ cuspInfinitySpace hN) :
    surfaceSpectralProjection hN B hB u ∈ cuspInfinitySpace hN := by
  have hcomm : Commute (surfaceResolvent hN) (cuspInfinityProjection hN) := by
    apply ContinuousLinearMap.ext
    intro f
    exact (cuspInfinityProjection_surfaceResolvent hN f).symm
  have he := KuznetsovRadial.surfaceSpectralProjection_commuting hN
    (cuspInfinityProjection hN) hcomm B hB u
  have hfix : cuspInfinityProjection hN u = u :=
    (cuspInfinitySpace hN).starProjection_eq_self_iff.mpr hu
  rw [hfix] at he
  rw [he]
  exact (cuspInfinitySpace hN).starProjection_apply_mem _

lemma surfaceAtom_mem_cuspInfinitySpace {N : ℕ} (hN : 0 < N) (r : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) (hu : u ∈ cuspInfinitySpace hN) :
    (surfaceAtom hN r u).val ∈ cuspInfinitySpace hN :=
  surfaceSpectralProjection_mem_cuspInfinitySpace hN {r} (measurableSet_singleton r) u hu

end

end Erdos287.SpectralGap
