module

public import Erdos287.MaassPoincare.EffectiveGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped MatrixGroups

lemma hyperbolic_null_preimage {s : Set ℂ} (hs : volume s = 0) :
    volume (((↑) : UpperHalfPlane → ℂ) ⁻¹' s) = 0 := by
  have hbase : (volume.comap ((↑) : UpperHalfPlane → ℂ)) (((↑) : UpperHalfPlane → ℂ) ⁻¹' s) = 0 := by
    rw [UpperHalfPlane.measurableEmbedding_coe.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hs
  rw [UpperHalfPlane.volume_def]
  exact (withDensity_absolutelyContinuous _ _) hbase

lemma complex_re_fiber_null (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  have he : {z : ℂ | z.re = a} =
      Complex.measurableEquivRealProd ⁻¹' ({a} ×ˢ (univ : Set ℝ)) := by ext z; simp
  have hp : MeasurableSet (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
    (measurableSet_singleton a).prod MeasurableSet.univ
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage hp.nullMeasurableSet]
  simp [Measure.volume_eq_prod, Measure.prod_prod]

/-- The actual modular-cell boundary has zero hyperbolic area. -/
lemma modular_boundary_null : volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  let C : Set UpperHalfPlane := ((↑) : UpperHalfPlane → ℂ) ⁻¹' Metric.sphere (0 : ℂ) 1
  let L (a : ℝ) : Set UpperHalfPlane := ((↑) : UpperHalfPlane → ℂ) ⁻¹' {z : ℂ | z.re = a}
  have hC : volume C = 0 := hyperbolic_null_preimage (Measure.addHaar_sphere volume (0 : ℂ) 1)
  have hL (a : ℝ) : volume (L a) = 0 := hyperbolic_null_preimage (complex_re_fiber_null a)
  apply measure_mono_null (t := (C ∪ L (1 / 2)) ∪ L (-1 / 2))
  · intro z hz
    rcases hz with ⟨hfd, hfdo⟩
    rcases hfd with ⟨hnorm, hre⟩
    by_cases hn : Complex.normSq (z : ℂ) = 1
    · apply Or.inl; apply Or.inl
      change (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      simp only [Metric.mem_sphere, dist_zero_right]
      rw [Complex.normSq_eq_norm_sq] at hn
      nlinarith [norm_nonneg (z : ℂ)]
    · have ha : |z.re| = 1 / 2 := by
        by_contra hne
        exact hfdo ⟨lt_of_le_of_ne hnorm (Ne.symm hn), lt_of_le_of_ne hre hne⟩
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp ha with he | he
      · exact Or.inl (Or.inr he)
      · exact Or.inr (by change z.re = -1 / 2; linarith)
  · exact measure_union_null (measure_union_null hC (hL _)) (hL _)

/-- The standard open modular cell covers almost every point under the actual effective group. -/
lemma effectiveModular_ae_covers :
    ∀ᵐ z : UpperHalfPlane ∂volume, ∃ g : effectiveModular, g • z ∈ ModularGroup.fdo := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.val_injective.countable
  let B : Set UpperHalfPlane :=
    ⋃ g : SL(2, ℤ), (fun z : UpperHalfPlane => g • z) ⁻¹' (ModularGroup.fd \ ModularGroup.fdo)
  have hB : volume B = 0 := by
    apply measure_iUnion_null
    intro g
    rw [(modular_measurePreserving g).measure_preimage
      (ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet).nullMeasurableSet]
    exact modular_boundary_null
  have hae : ∀ᵐ z : UpperHalfPlane ∂volume, z ∉ B := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hB
  filter_upwards [hae] with z hz
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨effectiveProjection g, ?_⟩
  rw [effectiveProjection_smul]
  by_contra h
  exact hz (mem_iUnion.mpr ⟨g, ⟨hg, h⟩⟩)

end Erdos287.MaassPoincare
