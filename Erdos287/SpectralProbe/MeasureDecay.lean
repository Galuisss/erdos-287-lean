module

public import Erdos287.SpectralProbe.DecayingWeight

/-! Exact summation of regular unit-window bounds with fourth-order spectral decay. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set

def lowRegularWindow (U : ℝ) : Set ℝ := Icc (1 / 4) U ∩ {r | Real.sqrt (r - 1 / 4) ≤ 10}
def highRegularWindow (U : ℝ) (j : ℕ) : Set ℝ := Icc (1 / 4) U ∩
  {r | 10 < Real.sqrt (r - 1 / 4) ∧ (j : ℝ) ≤ Real.sqrt (r - 1 / 4) ∧ Real.sqrt (r - 1 / 4) < j + 1}

lemma measurableSet_lowRegularWindow (U : ℝ) : MeasurableSet (lowRegularWindow U) :=
  measurableSet_Icc.inter (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma measurableSet_highRegularWindow (U : ℝ) (j : ℕ) : MeasurableSet (highRegularWindow U j) := by
  have hc : Continuous (fun r : ℝ => Real.sqrt (r - 1 / 4)) := by fun_prop
  exact measurableSet_Icc.inter ((isOpen_lt continuous_const hc).measurableSet.inter
    ((isClosed_le continuous_const hc).measurableSet.inter (isOpen_lt hc continuous_const).measurableSet))

lemma lowRegularWindow_disjoint_high (U : ℝ) (j : ℕ) :
    Disjoint (lowRegularWindow U) (highRegularWindow U j) := by
  apply Set.disjoint_left.mpr
  intro r hl hh
  exact not_lt_of_ge hl.2 hh.2.1

lemma highRegularWindow_pairwiseDisjoint (U : ℝ) : Pairwise (fun i j =>
    Disjoint (highRegularWindow U i) (highRegularWindow U j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro r hi hj
  have hfi := (Nat.floor_eq_iff (Real.sqrt_nonneg (r - 1 / 4))).mpr hi.2.2
  have hfj := (Nat.floor_eq_iff (Real.sqrt_nonneg (r - 1 / 4))).mpr hj.2.2
  exact hij (hfi.symm.trans hfj)

lemma regularWindow_cover (U : ℝ) : Icc (1 / 4) U = lowRegularWindow U ∪
    ⋃ j ∈ Finset.range (Nat.floor (Real.sqrt (max U 0)) + 1), highRegularWindow U j := by
  ext r
  constructor
  · intro hr
    by_cases hl : Real.sqrt (r - 1 / 4) ≤ 10
    · exact Or.inl ⟨hr, hl⟩
    · apply Or.inr
      have hfreq : Real.sqrt (r - 1 / 4) ≤ Real.sqrt (max U 0) := by
        apply Real.sqrt_le_sqrt
        have hh := hr.2
        have hm := le_max_left U 0
        linarith
      refine mem_iUnion.mpr ⟨Nat.floor (Real.sqrt (r - 1 / 4)), mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hfreq))
      · exact ⟨hr, lt_of_not_ge hl, Nat.floor_le (Real.sqrt_nonneg _), Nat.lt_floor_add_one _⟩
  · rintro (hl | hh)
    · exact hl.1
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hh
      obtain ⟨_, hr⟩ := mem_iUnion.mp hj
      exact hr.1

theorem decaying_regular_integral_of_windows (μ : Measure ℝ) [IsFiniteMeasure μ] (U : ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hlow : (∫ r in lowRegularWindow U, regularSurfaceWeight r ∂μ) ≤ Real.exp 300000 * E)
    (hhigh : ∀ j : ℕ, (∫ r in highRegularWindow U j, regularSurfaceWeight r ∂μ) ≤
      1000000 * (1 + ((j : ℝ) + 1 / 2)) * E) :
    (∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r ∂μ) ≤ (Real.exp 300000 + 4000000) * E := by
  have hiW := integrable_regularSurfaceWeight μ
  have hiD := integrable_decayingRegularSurfaceWeight μ
  have hlowD : (∫ r in lowRegularWindow U, decayingRegularSurfaceWeight r ∂μ) ≤ Real.exp 300000 * E :=
    (integral_mono hiD.integrableOn hiW.integrableOn decayingRegularSurfaceWeight_le).trans hlow
  have hhighD (j : ℕ) : (∫ r in highRegularWindow U j, decayingRegularSurfaceWeight r ∂μ) ≤
      4000000 * unitWindowBudget j * E := by
    have hα : 0 ≤ 1 / (1 + (j : ℝ)) ^ 4 := by positivity
    calc
      _ ≤ (1 / (1 + (j : ℝ)) ^ 4) * ∫ r in highRegularWindow U j, regularSurfaceWeight r ∂μ := by
        rw [← integral_const_mul]
        apply integral_mono_ae hiD.integrableOn (hiW.const_mul _).integrableOn
        filter_upwards [ae_restrict_mem (measurableSet_highRegularWindow U j)] with r hr
        exact decayingRegularSurfaceWeight_high j hr.2.2.1
      _ ≤ (1 / (1 + (j : ℝ)) ^ 4) * (1000000 * (1 + ((j : ℝ) + 1 / 2)) * E) :=
        mul_le_mul_of_nonneg_left (hhigh j) hα
      _ = (1000000 * E) * ((1 / (1 + (j : ℝ)) ^ 4) * (1 + ((j : ℝ) + 1 / 2))) := by ring
      _ ≤ (1000000 * E) * (4 * unitWindowBudget j) :=
        mul_le_mul_of_nonneg_left (unitWindowBudget_coefficient j) (by positivity)
      _ = _ := by ring
  let K := Nat.floor (Real.sqrt (max U 0)) + 1
  have hsplit : (∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r ∂μ) =
      (∫ r in lowRegularWindow U, decayingRegularSurfaceWeight r ∂μ) +
        ∑ j ∈ Finset.range K, ∫ r in highRegularWindow U j, decayingRegularSurfaceWeight r ∂μ := by
    rw [regularWindow_cover, setIntegral_union (by
      simp only [disjoint_iUnion_right]
      intro j hj
      exact lowRegularWindow_disjoint_high U j)
      (Finset.measurableSet_biUnion _ (fun j _ => measurableSet_highRegularWindow U j)) hiD.integrableOn hiD.integrableOn]
    rw [integral_biUnion_finset _ (fun j _ => measurableSet_highRegularWindow U j)
      (fun i _ j _ hij => highRegularWindow_pairwiseDisjoint U hij) (fun _ _ => hiD.integrableOn)]
  have hsum : (∑ j ∈ Finset.range K, ∫ r in highRegularWindow U j, decayingRegularSurfaceWeight r ∂μ) ≤ 4000000 * E := by
    calc
      _ ≤ ∑ j ∈ Finset.range K, 4000000 * unitWindowBudget j * E := Finset.sum_le_sum (fun j _ => hhighD j)
      _ = (4000000 * E) * ∑ j ∈ Finset.range K, unitWindowBudget j := by rw [Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (sum_unitWindowBudget_le_one K) (by positivity : 0 ≤ 4000000 * E)
  rw [hsplit]
  have hh := add_le_add hlowD hsum
  nlinarith

end

end Erdos287.SpectralProbe
