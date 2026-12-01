import Erdos287.SpectralProbe.BandMassCompatibility
import Erdos287.SpectralProbe.SurfaceDecay
import Erdos287.SpectralProbe.ExchangeBudget.Levels

/-! The common threshold atom of the closed regular and exceptional spectral windows. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

lemma decayingRegularSurfaceWeight_quarter : decayingRegularSurfaceWeight (1 / 4) = 1 := by
  norm_num [decayingRegularSurfaceWeight, regularSurfaceWeight]

/-- The threshold atom is paid by the actual regular-spectrum large sieve. -/
theorem quarter_atom_mass_bound {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)).real {1 / 4} ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let μ := surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)
  have hsingle : (∫ x in ({1 / 4} : Set ℝ), decayingRegularSurfaceWeight x ∂μ) = μ.real {1 / 4} := by
    simp [Measure.real, decayingRegularSurfaceWeight, regularSurfaceWeight]
  have hsub : ({1 / 4} : Set ℝ) ⊆ Icc (1 / 4) U := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨le_rfl, hU⟩
  calc
    _ = ∫ x in ({1 / 4} : Set ℝ), decayingRegularSurfaceWeight x ∂μ := hsingle.symm
    _ ≤ ∫ x in Icc (1 / 4) U, decayingRegularSurfaceWeight x ∂μ :=
      setIntegral_mono_set (integrable_decayingRegularSurfaceWeight μ).integrableOn
        (Filter.Eventually.of_forall decayingRegularSurfaceWeight_nonneg) (Filter.Eventually.of_forall (fun x hx => hsub hx))
    _ ≤ _ := by
      simpa only [μ, starRingEnd_apply] using fixed_regular_decaying_surface_large_sieve hN U I a hP hn0 hnP

def strictExceptionalSurfaceMass {N : ℕ} (hN : 0 < N) (U Y : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∫ x in Ico (1 / 4 - (7 / 64 : ℝ) ^ 2) (1 / 4), Y ^ (2 * Real.sqrt (1 / 4 - x))
    ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)

lemma growth_singleton_quarter (μ : Measure ℝ) (Y : ℝ) :
    (∫ x in ({1 / 4} : Set ℝ), Y ^ (2 * Real.sqrt (1 / 4 - x)) ∂μ) = μ.real {1 / 4} := by
  simp [Measure.real]

/-- The closed exceptional interval is its strict interval plus the actual threshold atom. -/
theorem exceptionalSurfaceMass_strict_add_atom {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalSurfaceMass hN U Y I a hn0 = strictExceptionalSurfaceMass hN U Y I a hn0 +
      (surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)).real {1 / 4} := by
  let μ := surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => star (a n)) hn0)
  let l : ℝ := 1 / 4 - (7 / 64 : ℝ) ^ 2
  have hl : l ≤ 1 / 4 := by dsimp [l]; norm_num
  have hw : Continuous (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) :=
    (Real.continuous_const_rpow hY.ne').comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hi : IntegrableOn (fun x : ℝ => Y ^ (2 * Real.sqrt (1 / 4 - x))) (Icc l (1 / 4)) μ :=
    hw.continuousOn.integrableOn_compact isCompact_Icc
  have hs : ({1 / 4} : Set ℝ) ⊆ Icc l (1 / 4) := by simpa using hl
  have hd : Disjoint (Ico l (1 / 4)) ({1 / 4} : Set ℝ) := by simp
  have he := setIntegral_union hd (measurableSet_singleton (1 / 4 : ℝ))
    (hi.mono_set Ico_subset_Icc_self) (hi.mono_set hs)
  rw [Ico_union_right hl, growth_singleton_quarter] at he
  exact he

def sourceQuarterAtomEnvelope {L : ℝ} (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, ‖levelLogWeight (Real.log ((l : ℝ) / L))‖ *
    (surfaceSpectralMeasure l.pos (bandCoefficientVector l.pos U I (fun n => star (a n)) hn0)).real {1 / 4}

/-- The extra closed-window atom in an entire source level sum is an ordinary spectral error. -/
theorem sourceQuarterAtomEnvelope_bound {L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    sourceQuarterAtomEnvelope (L := L) U I a hn0 ≤
      27 * Real.exp 301000 * (L + P) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let A : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold sourceQuarterAtomEnvelope
  calc
    _ ≤ ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, ‖levelLogWeight (Real.log ((l : ℝ) / L))‖ *
        (Real.exp 301000 * (1 + P / (l : ℕ)) * A) := by
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul_of_nonneg_left (quarter_atom_mass_bound l.pos U hU I a hP hn0 hnP) (norm_nonneg _)
    _ = (Real.exp 301000 * A) * (∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        ‖levelLogWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      push_cast
      ring
    _ ≤ (Real.exp 301000 * A) * (27 * (L + P)) :=
      mul_le_mul_of_nonneg_left (ExchangeBudget.source_level_factor_sum_le hL hP.le) (by positivity)
    _ = _ := by dsimp [A]; ring

end
end Erdos287.SpectralProbe
