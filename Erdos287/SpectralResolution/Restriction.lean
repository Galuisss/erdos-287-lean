module

public import Erdos287.SpectralResolution.SpectrumComplex

/-! Restriction of the true scalar spectral measure by its own spectral projection. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem scalarMeasure_spectralProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    scalarMeasure R hR (spectralProjection R hR s hs u) = (scalarMeasure R hR u).restrict s := by
  apply Measure.ext
  intro t ht
  rw [Measure.restrict_apply ht]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (scalarMeasure R hR (spectralProjection R hR s hs u)).real t =
    (scalarMeasure R hR u).real (t ∩ s)
  rw [← spectralValue_norm_sq R hR t ht, ← spectralValue_norm_sq R hR (t ∩ s) (ht.inter hs)]
  change ‖spectralProjection R hR t ht (spectralProjection R hR s hs u)‖ ^ 2 =
    ‖spectralProjection R hR (t ∩ s) (ht.inter hs) u‖ ^ 2
  have he := congrArg (fun T : H →L[ℂ] H => T u) (spectralProjection_inter R hR t s ht hs)
  exact congrArg (fun x : H => ‖x‖ ^ 2) he.symm

theorem scalarMeasure_spectralProjection_ae_mem (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    ∀ᵐ r ∂scalarMeasure R hR (spectralProjection R hR s hs u), r ∈ s := by
  rw [scalarMeasure_spectralProjection]
  exact ae_restrict_mem hs

theorem integral_scalarMeasure_spectralProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) (w : spectrum ℝ R → ℝ) :
    (∫ r, w r ∂scalarMeasure R hR (spectralProjection R hR s hs u)) =
      ∫ r in s, w r ∂scalarMeasure R hR u := by
  rw [scalarMeasure_spectralProjection]

theorem integral_scalarMeasure_finite_partition {ι : Type*} (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (u : H) (I : Finset ι) (s : ι → Set (spectrum ℝ R)) (hs : ∀ i, MeasurableSet (s i))
    (hdisj : Set.Pairwise (↑I) (fun i j => Disjoint (s i) (s j)))
    (hcover : ∀ᵐ r ∂scalarMeasure R hR u, ∃ i ∈ I, r ∈ s i)
    (w : BoundedBorelFunction (spectrum ℝ R)) :
    (∫ r, w r ∂scalarMeasure R hR u) =
      ∑ i ∈ I, ∫ r, w r ∂scalarMeasure R hR (spectralProjection R hR (s i) (hs i) u) := by
  have hmem : ∀ᵐ r ∂scalarMeasure R hR u, r ∈ ⋃ i ∈ I, s i := by
    filter_upwards [hcover] with r hr
    simpa only [Set.mem_iUnion, exists_prop] using hr
  have he := Measure.restrict_eq_self_of_ae_mem hmem
  calc
    _ = ∫ r in ⋃ i ∈ I, s i, w r ∂scalarMeasure R hR u := by rw [he]
    _ = ∑ i ∈ I, ∫ r in s i, w r ∂scalarMeasure R hR u :=
      integral_biUnion_finset I (fun i _ => hs i) hdisj
        (fun _ _ => ((w.memLp _).integrable (by norm_num)).integrableOn)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_scalarMeasure_spectralProjection]

end Erdos287.SpectralResolution
