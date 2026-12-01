module

public import Erdos287.SpectralProbe.RegularWeight

/-! The integrable fourth-order spectral decay and its explicit unit-window budget. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory

def decayingRegularSurfaceWeight (r : ℝ) : ℝ :=
  regularSurfaceWeight r / (1 + Real.sqrt (r - 1 / 4)) ^ 4

lemma decayingRegularSurfaceWeight_nonneg (r : ℝ) : 0 ≤ decayingRegularSurfaceWeight r :=
  div_nonneg (regularSurfaceWeight_nonneg r) (by positivity)

lemma decayingRegularSurfaceWeight_continuous : Continuous decayingRegularSurfaceWeight := by
  apply regularSurfaceWeight_continuous.div (by fun_prop)
  intro r
  positivity

lemma decayingRegularSurfaceWeight_le (r : ℝ) : decayingRegularSurfaceWeight r ≤ regularSurfaceWeight r := by
  have hs := Real.sqrt_nonneg (r - 1 / 4)
  have hp : (1 : ℝ) ≤ (1 + Real.sqrt (r - 1 / 4)) ^ 4 := one_le_pow₀ (by linarith)
  unfold decayingRegularSurfaceWeight
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [regularSurfaceWeight_nonneg r]

lemma decayingRegularSurfaceWeight_high {r : ℝ} (j : ℕ)
    (hj : (j : ℝ) ≤ Real.sqrt (r - 1 / 4)) :
    decayingRegularSurfaceWeight r ≤ (1 / (1 + (j : ℝ)) ^ 4) * regularSurfaceWeight r := by
  have hp : (1 + (j : ℝ)) ^ 4 ≤ (1 + Real.sqrt (r - 1 / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hrec := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 + (j : ℝ)) ^ 4) hp
  have hh := mul_le_mul_of_nonneg_right hrec (regularSurfaceWeight_nonneg r)
  simpa only [decayingRegularSurfaceWeight, div_eq_mul_inv, one_mul, mul_comm] using hh

lemma integrable_regularSurfaceWeight (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable regularSurfaceWeight μ := by
  apply Integrable.of_bound regularSurfaceWeight_continuous.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (regularSurfaceWeight_nonneg r)]
    exact regularSurfaceWeight_le_one r)

lemma integrable_decayingRegularSurfaceWeight (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable decayingRegularSurfaceWeight μ := by
  apply Integrable.of_bound decayingRegularSurfaceWeight_continuous.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (decayingRegularSurfaceWeight_nonneg r)]
    exact (decayingRegularSurfaceWeight_le r).trans (regularSurfaceWeight_le_one r))

def unitWindowBudget (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)

lemma unitWindowBudget_nonneg (j : ℕ) : 0 ≤ unitWindowBudget j := by
  unfold unitWindowBudget
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

lemma unitWindowBudget_coefficient (j : ℕ) :
    (1 / (1 + (j : ℝ)) ^ 4) * (1 + ((j : ℝ) + 1 / 2)) ≤ 4 * unitWindowBudget j := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 : 0 < (j : ℝ) + 1 := by positivity
  have h2 : 0 < (j : ℝ) + 2 := by positivity
  have ht : unitWindowBudget j = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    unfold unitWindowBudget
    field_simp
    ring
  rw [ht]
  have he : (1 / (1 + (j : ℝ)) ^ 4) * (1 + ((j : ℝ) + 1 / 2)) =
      (1 + ((j : ℝ) + 1 / 2)) / ((j : ℝ) + 1) ^ 4 := by ring
  rw [he, mul_one_div]
  apply (div_le_div_iff₀ (pow_pos h1 4) (mul_pos h1 h2)).mpr
  nlinarith [pow_nonneg hj 3, pow_nonneg hj 4]

lemma sum_unitWindowBudget (K : ℕ) :
    (∑ j ∈ Finset.range K, unitWindowBudget j) = 1 - 1 / ((K : ℝ) + 1) := by
  induction K with
  | zero => norm_num [unitWindowBudget]
  | succ K hK =>
    rw [Finset.sum_range_succ, hK]
    simp only [unitWindowBudget, Nat.cast_add, Nat.cast_one]
    ring

lemma sum_unitWindowBudget_le_one (K : ℕ) : (∑ j ∈ Finset.range K, unitWindowBudget j) ≤ 1 := by
  rw [sum_unitWindowBudget]
  have hh : 0 ≤ 1 / ((K : ℝ) + 1) := by positivity
  linarith

end

end Erdos287.SpectralProbe
