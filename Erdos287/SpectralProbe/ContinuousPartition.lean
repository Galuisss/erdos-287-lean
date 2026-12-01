import Erdos287.SpectralProbe.ProjectionBounds
import Erdos287.SpectralProbe.RegularSieve
import Erdos287.SpectralResolution.Restriction

/-! Reassembly of the genuine spectral measure from low and unit high-frequency windows. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def lowFrequencySet (R : H →L[ℂ] H) : Set (spectrum ℝ R) :=
  {r | Real.sqrt (r.val - 1 / 4) ≤ 10}

def highFrequencySet (R : H →L[ℂ] H) (j : ℕ) : Set (spectrum ℝ R) :=
  {r | 10 < Real.sqrt (r.val - 1 / 4) ∧ (j : ℝ) ≤ Real.sqrt (r.val - 1 / 4) ∧
    Real.sqrt (r.val - 1 / 4) < j + 1}

lemma measurableSet_lowFrequencySet (R : H →L[ℂ] H) : MeasurableSet (lowFrequencySet R) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma measurableSet_highFrequencySet (R : H →L[ℂ] H) (j : ℕ) : MeasurableSet (highFrequencySet R j) := by
  have hc : Continuous (fun r : spectrum ℝ R => Real.sqrt (r.val - 1 / 4)) := by fun_prop
  change MeasurableSet ({r : spectrum ℝ R | 10 < Real.sqrt (r.val - 1 / 4)} ∩
    ({r : spectrum ℝ R | (j : ℝ) ≤ Real.sqrt (r.val - 1 / 4)} ∩
      {r : spectrum ℝ R | Real.sqrt (r.val - 1 / 4) < j + 1}))
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    ((isClosed_le continuous_const hc).measurableSet.inter (isOpen_lt hc continuous_const).measurableSet)

lemma highFrequencySet_pairwiseDisjoint (R : H →L[ℂ] H) : Pairwise (fun i j =>
    Disjoint (highFrequencySet R i) (highFrequencySet R j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro r hi hj
  have hfi := (Nat.floor_eq_iff (Real.sqrt_nonneg (r.val - 1 / 4))).mpr hi.2
  have hfj := (Nat.floor_eq_iff (Real.sqrt_nonneg (r.val - 1 / 4))).mpr hj.2
  exact hij (hfi.symm.trans hfj)

lemma lowFrequencySet_disjoint_high (R : H →L[ℂ] H) (j : ℕ) :
    Disjoint (lowFrequencySet R) (highFrequencySet R j) := by
  apply Set.disjoint_left.mpr
  intro r hl hh
  exact not_lt_of_ge hl hh.1

variable [CompleteSpace H]

theorem continuous_frequency_split (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {T : ℝ} (_hT : 0 ≤ T)
    (hrange : ∀ᵐ r ∂scalarMeasure R hR u, Real.sqrt (r.val - 1 / 4) ≤ T) :
    (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) =
      (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
        (spectralProjection R hR (lowFrequencySet R) (measurableSet_lowFrequencySet R) u)) +
      ∑ j ∈ Finset.range (Nat.floor T + 1),
        ∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
          (spectralProjection R hR (highFrequencySet R j) (measurableSet_highFrequencySet R j) u) := by
  let I := Finset.range (Nat.floor T + 1)
  let U : Set (spectrum ℝ R) := lowFrequencySet R ∪ ⋃ j ∈ I, highFrequencySet R j
  have hcov : ∀ᵐ r ∂scalarMeasure R hR u, r ∈ U := by
    filter_upwards [hrange] with r hr
    by_cases ht : Real.sqrt (r.val - 1 / 4) ≤ 10
    · exact Or.inl ht
    · apply Or.inr
      refine mem_iUnion.mpr ⟨Nat.floor (Real.sqrt (r.val - 1 / 4)), mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hr))
      · exact ⟨lt_of_not_ge ht, Nat.floor_le (Real.sqrt_nonneg _), Nat.lt_floor_add_one _⟩
  have hwhole : (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) =
      ∫ r in U, regularSpectralWeight R r ∂scalarMeasure R hR u := by
    rw [Measure.restrict_eq_self_of_ae_mem hcov]
  have hint : Integrable (regularSpectralWeight R) (scalarMeasure R hR u) :=
    ((regularSpectralWeight R).memLp _).integrable (by norm_num)
  rw [hwhole]
  change (∫ r in lowFrequencySet R ∪ ⋃ j ∈ I, highFrequencySet R j,
    regularSpectralWeight R r ∂scalarMeasure R hR u) = _
  rw [setIntegral_union (by
    simp only [disjoint_iUnion_right]
    intro j hj
    exact lowFrequencySet_disjoint_high R j)
    (Finset.measurableSet_biUnion I (fun j _ => measurableSet_highFrequencySet R j)) hint.integrableOn hint.integrableOn]
  rw [integral_biUnion_finset I (fun j _ => measurableSet_highFrequencySet R j)
    (fun i _ j _ hij => highFrequencySet_pairwiseDisjoint R hij) (fun _ _ => hint.integrableOn)]
  simp_rw [integral_scalarMeasure_spectralProjection]
  rfl

theorem continuous_regular_bound_of_windows (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {T E : ℝ} (hT : 1 ≤ T) (hE : 0 ≤ E)
    (hrange : ∀ᵐ r ∂scalarMeasure R hR u, Real.sqrt (r.val - 1 / 4) ≤ T)
    (hlow : (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
      (spectralProjection R hR (lowFrequencySet R) (measurableSet_lowFrequencySet R) u)) ≤ Real.exp 300000 * E)
    (hhigh : ∀ j ∈ Finset.range (Nat.floor T + 1),
      (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
        (spectralProjection R hR (highFrequencySet R j) (measurableSet_highFrequencySet R j) u)) ≤
          1000000 * (1 + ((j : ℝ) + 1 / 2)) * E) :
    (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) ≤ Real.exp 300000 * (1 + T) ^ 2 * E := by
  have hT0 : 0 ≤ T := by linarith
  rw [continuous_frequency_split R hR u hT0 hrange]
  have hsum : (∑ j ∈ Finset.range (Nat.floor T + 1),
      ∫ r, regularSpectralWeight R r ∂scalarMeasure R hR
        (spectralProjection R hR (highFrequencySet R j) (measurableSet_highFrequencySet R j) u)) ≤
      1000000 * (T + 2) ^ 2 * E := by
    calc
      _ ≤ ∑ j ∈ Finset.range (Nat.floor T + 1), 1000000 * (1 + ((j : ℝ) + 1 / 2)) * E :=
        Finset.sum_le_sum hhigh
      _ ≤ ∑ _j ∈ Finset.range (Nat.floor T + 1), 1000000 * (T + 2) * E := by
        apply Finset.sum_le_sum
        intro j hj
        have hjN : j ≤ Nat.floor T := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hjR : (j : ℝ) ≤ Nat.floor T := by exact_mod_cast hjN
        have hjT := hjR.trans (Nat.floor_le hT0)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hE
      _ = ((Nat.floor T : ℕ) + 1 : ℝ) * (1000000 * (T + 2) * E) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
      _ ≤ (T + 2) * (1000000 * (T + 2) * E) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hh := Nat.floor_le hT0
        linarith
      _ = _ := by ring
  calc
    _ ≤ Real.exp 300000 * E + 1000000 * (T + 2) ^ 2 * E := add_le_add hlow hsum
    _ = (Real.exp 300000 + 1000000 * (T + 2) ^ 2) * E := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (regular_frequency_budget hT) hE

end

end Erdos287.SpectralProbe
