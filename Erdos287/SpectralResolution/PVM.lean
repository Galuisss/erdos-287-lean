module

public import Erdos287.SpectralResolution.Borel
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology symmDiff
open MeasureTheory Filter Set

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Erdos287.SpectralResolution

section IndicatorConvergence
variable {K : Type*} [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
  (s : ℕ → Set K) (hs : ∀ n, MeasurableSet (s n))

private def finiteUnion (F : Finset ℕ) : Set K := ⋃ n ∈ F, s n

include hs in
private theorem finiteUnion_measurable (F : Finset ℕ) : MeasurableSet (finiteUnion s F) := by
  exact Finset.measurableSet_biUnion _ (fun n _ => hs n)

private theorem finiteUnion_mono : Monotone (finiteUnion s) := by
  intro F G hFG x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
  rcases Set.mem_iUnion.mp hn with ⟨hnF, hxn⟩
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hFG hnF, hxn⟩⟩

private theorem finiteUnion_iUnion : (⋃ F : Finset ℕ, finiteUnion s F) = ⋃ n, s n := by
  ext x
  simp only [finiteUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨F, n, _, hxn⟩; exact ⟨n, hxn⟩
  · rintro ⟨n, hxn⟩; exact ⟨{n}, n, Finset.mem_singleton_self n, hxn⟩

include hs in
private theorem tendsto_finiteUnion_symmDiff :
    Tendsto (fun F : Finset ℕ => μ (finiteUnion s F ∆ ⋃ n, s n)) atTop (𝓝 0) := by
  have hsub (F : Finset ℕ) : finiteUnion s F ⊆ ⋃ n, s n := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, (Set.mem_iUnion.mp hn).2⟩
  have hi : (⋂ F : Finset ℕ, ((⋃ n, s n) \ finiteUnion s F)) = ∅ := by
    rw [← Set.sdiff_iUnion, finiteUnion_iUnion, Set.sdiff_self]
  have ha : Antitone (fun F : Finset ℕ => (⋃ n, s n) \ finiteUnion s F) := by
    intro F G hFG
    exact Set.sdiff_subset_sdiff_right (finiteUnion_mono s hFG)
  have hm := tendsto_measure_iInter_atTop
    (μ := μ) (fun F => ((MeasurableSet.iUnion hs).diff (finiteUnion_measurable s hs F)).nullMeasurableSet)
    ha ⟨∅, measure_ne_top _ _⟩
  simp only [hi, measure_empty] at hm
  convert hm using 1
  funext F
  rw [symmDiff_of_le (hsub F)]
  rfl

theorem indicatorConstLp_hasSum (hst : Pairwise fun n m => Disjoint (s n) (s m)) :
    HasSum (fun n => indicatorConstLp (μ := μ) 2 (hs n) (measure_ne_top _ _) (1 : ℝ))
      (indicatorConstLp 2 (MeasurableSet.iUnion hs) (measure_ne_top _ _) (1 : ℝ)) := by
  have ht := tendsto_indicatorConstLp_set (μ := μ) (p := 2)
    (s := ⋃ n, s n) (hs := MeasurableSet.iUnion hs) (hμs := measure_ne_top _ _)
    (t := finiteUnion s) (ht := finiteUnion_measurable s hs)
    (hμt := fun _ => measure_ne_top _ _) (c := (1 : ℝ)) (by norm_num)
    (tendsto_finiteUnion_symmDiff μ s hs)
  change Tendsto _ atTop _
  convert ht using 1
  funext F
  induction F using Finset.induction_on with
  | empty => simp [finiteUnion, indicatorConstLp_empty]
  | @insert n F hn hF =>
    have hd : Disjoint (s n) (finiteUnion s F) := by
      apply Set.disjoint_left.mpr
      intro x hxn hxF
      rcases Set.mem_iUnion.mp hxF with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨hmF, hxm⟩
      have hnm : n ≠ m := by
        intro heq
        subst m
        exact hn hmF
      exact Set.disjoint_left.mp (hst hnm) hxn hxm
    have he : finiteUnion s (insert n F) = s n ∪ finiteUnion s F := by
      simp [finiteUnion]
    rw [Finset.sum_insert hn, hF]
    have hi := indicatorConstLp_disjoint_union (p := 2) (μ := μ) (hs n)
      (finiteUnion_measurable s hs F) (measure_ne_top _ _) (measure_ne_top _ _) hd (1 : ℝ)
    simpa only [he] using hi.symm

end IndicatorConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Countable disjoint unions of spectral projections converge strongly. -/
theorem spectralProjection_hasSum (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : ℕ → Set (spectrum ℝ R)) (hs : ∀ n, MeasurableSet (s n))
    (hst : Pairwise fun n m => Disjoint (s n) (s m)) (u : H) :
    HasSum (fun n => spectralProjection R hR (s n) (hs n) u)
      (spectralProjection R hR (⋃ n, s n) (MeasurableSet.iUnion hs) u) := by
  exact (cyclicIsometry R hR u).toContinuousLinearMap.hasSum
    (indicatorConstLp_hasSum (scalarMeasure R hR u) s hs hst)

/-- The projection-valued spectral measure, expressed on real Borel sets. -/
def realProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) : H →L[ℂ] H :=
  spectralProjection R hR (Subtype.val ⁻¹' B) (hB.preimage measurable_subtype_coe)

theorem realProjection_isStarProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) : IsStarProjection (realProjection R hR B hB) :=
  spectralProjection_isStarProjection R hR _ _

@[simp] theorem realProjection_empty (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    realProjection R hR ∅ MeasurableSet.empty = 0 := spectralProjection_empty R hR

@[simp] theorem realProjection_univ (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    realProjection R hR Set.univ MeasurableSet.univ = 1 := spectralProjection_univ R hR

theorem realProjection_inter (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    realProjection R hR (B ∩ C) (hB.inter hC) =
      realProjection R hR B hB * realProjection R hR C hC :=
  spectralProjection_inter R hR _ _ _ _

theorem realProjection_hasSum (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (hdisj : Pairwise fun n m => Disjoint (B n) (B m)) (u : H) :
    HasSum (fun n => realProjection R hR (B n) (hB n) u)
      (realProjection R hR (⋃ n, B n) (MeasurableSet.iUnion hB) u) := by
  have hh := spectralProjection_hasSum R hR (fun n => Subtype.val ⁻¹' B n)
    (fun n => (hB n).preimage measurable_subtype_coe)
    (fun n m hnm => (hdisj hnm).preimage Subtype.val) u
  simpa only [realProjection, Set.preimage_iUnion] using hh

theorem realProjection_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) (u : H) :
    inner ℂ u (realProjection R hR B hB u) = ((realScalarMeasure R hR u).real B : ℂ) := by
  rw [realScalarMeasure, measureReal_def, Measure.map_apply measurable_subtype_coe hB]
  exact spectralProjection_inner R hR _ _ u

theorem realProjection_eq_zero_of_scalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hzero : ∀ u : H, realScalarMeasure R hR u B = 0) : realProjection R hR B hB = 0 := by
  ext u
  apply norm_eq_zero.mp
  have hn := spectralValue_norm_sq R hR (Subtype.val ⁻¹' B)
    (hB.preimage measurable_subtype_coe) u
  change ‖realProjection R hR B hB u‖ ^ 2 = _ at hn
  have hm := hzero u
  rw [realScalarMeasure, Measure.map_apply measurable_subtype_coe hB] at hm
  rw [measureReal_def, hm, ENNReal.toReal_zero] at hn
  exact sq_eq_zero_iff.mp hn

theorem resolvent_realProjection_support {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : HilbertResolvent.EnergyEmbedding H V) :
    realProjection D.resolvent D.resolvent_isSelfAdjoint (Set.Icc 0 1)ᶜ
      (measurableSet_Icc.compl) = 0 :=
  realProjection_eq_zero_of_scalarMeasure _ _ _ _ (resolvent_scalarMeasure_support D)

end Erdos287.SpectralResolution
