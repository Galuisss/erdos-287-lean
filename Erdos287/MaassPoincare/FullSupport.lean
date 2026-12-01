module

public import Erdos287.MaassPoincare.CoordinateIntegration
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise NNReal ENNReal

lemma baseMeasure_absolutelyContinuous_hyperbolic :
    (volume.comap UpperHalfPlane.coe) ≪ (volume : Measure UpperHalfPlane) := by
  rw [UpperHalfPlane.volume_def]
  change (volume.comap UpperHalfPlane.coe) ≪ (volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))
  apply withDensity_absolutelyContinuous' measurable_hyperbolicDensity.coe_nnreal_ennreal.aemeasurable
  filter_upwards with z
  have hp : (0 : ℝ) < (hyperbolicDensity z : ℝ) := by
    rw [hyperbolicDensity_coe]
    positivity
  have hn : hyperbolicDensity z ≠ 0 := by exact_mod_cast hp.ne'
  exact_mod_cast hn

/-- Hyperbolic area has full topological support on the actual upper half-plane. -/
instance : Measure.IsOpenPosMeasure (volume : Measure UpperHalfPlane) := by
  have : Measure.IsOpenPosMeasure (volume.comap UpperHalfPlane.coe) :=
    Measure.IsOpenPosMeasure.comap (volume : Measure ℂ) UpperHalfPlane.isOpenEmbedding_coe
  exact baseMeasure_absolutelyContinuous_hyperbolic.isOpenPosMeasure

/-- Continuous invariant representatives are determined by their genuine quotient `L²`/a.e. class. -/
lemma continuous_invariant_eq_of_ae {N : ℕ} {f g : UpperHalfPlane → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfi : ∀ (h : effectiveGamma0 N) z, f (h • z) = f z)
    (hgi : ∀ (h : effectiveGamma0 N) z, g (h • z) = g z)
    (he : f =ᵐ[volume.restrict (congruenceDomain N)] g) : f = g := by
  let T : Set UpperHalfPlane := {z | f z ≠ g z}
  have hTm : MeasurableSet T := (isClosed_eq hf hg).measurableSet.compl
  have hTD : volume (T ∩ congruenceDomain N) = 0 := by
    have hh : (volume.restrict (congruenceDomain N)) T = 0 := (ae_iff.mp he)
    rwa [Measure.restrict_apply hTm] at hh
  have hTi (h : effectiveGamma0 N) : h • T = T := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change (f (h⁻¹ • z) ≠ g (h⁻¹ • z)) ↔ (f z ≠ g z)
    rw [hfi, hgi]
  have hT : volume T = 0 :=
    (isFundamentalDomain_congruenceDomain N).measure_zero_of_invariant T hTi hTD
  have hfull : f =ᵐ[volume] g := ae_iff.mpr hT
  exact Measure.eq_of_ae_eq hfull hf hg

/-- The fixed compact seed gives an actual nonzero vector in the true quotient Hilbert space. -/
lemma compactPoincareL2_ne_zero {N : ℕ} (hN : 0 < N) (n : ℤ) : compactPoincareL2 hN n ≠ 0 := by
  intro hzero
  have hP := memLp_seriesOnSurface hN n compactSeed_continuous (by norm_num : (0 : ℝ) < 3 / 2)
    (fun _ hy => compactSeed_support hy)
  have hz : MemLp (0 : CongruenceSurface N → ℂ) 2 (quotientArea N) := MemLp.zero
  have hae : seriesOnSurface N n compactSeed =ᵐ[quotientArea N] (0 : CongruenceSurface N → ℂ) := by
    apply (hP.toLp_eq_toLp_iff hz).mp
    change compactPoincareL2 hN n = 0
    exact hzero
  change ∀ᵐ u ∂(volume.restrict (congruenceDomain N)).map (surfaceProjection N),
    seriesOnSurface N n compactSeed u = 0 at hae
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  have hs := ae_of_ae_map hπ.aemeasurable hae
  change series N n compactSeed =ᵐ[volume.restrict (congruenceDomain N)] (0 : UpperHalfPlane → ℂ) at hs
  have he := continuous_invariant_eq_of_ae (compact_series_continuous hN n) continuous_zero
    (invariant_effective_of_gamma (series_invariant n compactSeed)) (fun _ _ => rfl) hs
  exact compact_series_ne_zero hN n he

end Erdos287.MaassPoincare
