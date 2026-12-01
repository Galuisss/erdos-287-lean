import Erdos287.Perron.BoxInversion
import Erdos287.Perron.WeightError
import Erdos287.Perron.Estimate

/-! The explicit small-conductor Möbius partial-sum estimate. -/

noncomputable section

open Complex Real MeasureTheory Filter Topology Finset
open scoped ArithmeticFunction.Moebius

namespace Erdos287.Perron

attribute [local irreducible] boxWeight boxKernel

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The genuine Möbius sum with four hundred averaged endpoints. -/
def smoothedMoebiusSum (h x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x * Real.exp (400 * h)⌋₊,
    moebiusTwist χ n * (boxWeight h 400 (n / x) : ℂ)

set_option maxHeartbeats 1000000 in
/-- The concrete average equals its inverse-L Perron contour integral. -/
theorem smoothedMoebiusSum_eq_contour {h x : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hx : 0 < x) :
    smoothedMoebiusSum χ h x = verticalIntegral (moebiusIntegrand χ x h) 2 := by
  have ha0 : moebiusTwist χ 0 = 0 := by simp [moebiusTwist]
  have ha : LSeriesSummable (moebiusTwist χ) 2 :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ norm_moebiusTwist_le_one χ n) (by norm_num)
  have hsum := hasSum_boxWeighted_lSeries (a := moebiusTwist χ) ha0 ha hh hh1 hx 399
  have hcontour : verticalIntegral (fun s ↦ (x : ℂ) ^ s * (boxKernel h s ^ 400 / s) *
      LSeries (moebiusTwist χ) s) 2 = verticalIntegral (moebiusIntegrand χ x h) 2 := by
    rw [verticalIntegral_eq, verticalIntegral_eq]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [LSeries_moebiusTwist_eq_inv χ (by simp)]
    unfold moebiusIntegrand
    simp only [div_eq_mul_inv]
    ac_rfl
  change HasSum (fun n : ℕ ↦ moebiusTwist χ n * (boxWeight h 400 (n / x) : ℂ))
    (verticalIntegral (fun s ↦ (x : ℂ) ^ s * (boxKernel h s ^ 400 / s) *
      LSeries (moebiusTwist χ) s) 2) at hsum
  rw [hcontour] at hsum
  have hfinite : ∀ n ∉ Icc 1 ⌊x * Real.exp (400 * h)⌋₊,
      moebiusTwist χ n * (boxWeight h 400 (n / x) : ℂ) = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0, ha0]
    have hN : ⌊x * Real.exp (400 * h)⌋₊ < n := by
      simp only [mem_Icc, not_and_or, not_le] at hn
      omega
    have hY : x * Real.exp (400 * h) < (n : ℝ) :=
      (Nat.floor_lt (by positivity : (0 : ℝ) ≤ x * Real.exp (400 * h))).mp hN
    have hweight : boxWeight h 400 (n / x) = 0 := by
      apply boxWeight_eq_zero hh.le
      rw [lt_div_iff₀ hx]
      simpa [mul_comm] using hY
    simp [hweight]
  have hfiniteSum : (∑' n : ℕ, moebiusTwist χ n * (boxWeight h 400 (n / x) : ℂ)) =
      ∑ n ∈ Icc 1 ⌊x * Real.exp (400 * h)⌋₊,
        moebiusTwist χ n * (boxWeight h 400 (n / x) : ℂ) := tsum_eq_sum hfinite
  exact hfiniteSum.symm.trans hsum.tsum_eq

omit [NeZero q] in
/-- Averaging changes the Möbius sum only within the explicit endpoint window. -/
theorem norm_smoothedMoebiusSum_sub_le {h x : ℝ} (hh : 0 ≤ h) (hx : 0 < x) :
    ‖smoothedMoebiusSum χ h x - moebiusSum χ x‖ ≤
      x * (Real.exp (400 * h) - 1) + 1 := by
  have hY : x ≤ x * Real.exp (400 * h) := by
    exact le_mul_of_one_le_right hx.le (Real.one_le_exp (by positivity))
  have hone : ∀ n ∈ Icc 1 ⌊x⌋₊, boxWeight h 400 ((n : ℝ) / x) = 1 := by
    intro n hn
    apply boxWeight_eq_one hh
    · apply div_pos _ hx
      exact_mod_cast (zero_lt_one.trans_le (mem_Icc.mp hn).1)
    · apply (div_le_one hx).mpr
      have hnT : (n : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (mem_Icc.mp hn).2
      exact hnT.trans (Nat.floor_le hx.le)
  have hbound := norm_weighted_partialSum_sub_le (a := moebiusTwist χ)
    (w := fun n : ℕ ↦ boxWeight h 400 (n / x)) (A := 1)
    (by norm_num) hx.le hY
    (fun n _ ↦ norm_moebiusTwist_le_one χ n)
    (fun n _ ↦ boxWeight_mem_Icc h 400 _) hone
  change ‖smoothedMoebiusSum χ h x - moebiusSum χ x‖ ≤
    1 * (x * Real.exp (400 * h) - x + 1) at hbound
  convert hbound using 1; ring

/-- The explicit Möbius partial-sum estimate for every nonprincipal small-conductor character. -/
theorem norm_moebiusSum_le_power (hχ : χ ≠ 1) {T : ℝ}
    (hT : Real.exp 1000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 1000000 : ℝ)) :
    ‖moebiusSum χ T‖ ≤ 2000 * T ^ (1 - 1 / 100000 : ℝ) := by
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hh : 0 < T ^ (-(1 / 100000 : ℝ)) := Real.rpow_pos_of_pos hTpos _
  have hh1 : T ^ (-(1 / 100000 : ℝ)) ≤ 1 :=
    (Erdos287.mobius_smoothing_width_le hT).trans (by norm_num)
  have havg : ‖smoothedMoebiusSum χ (T ^ (-(1 / 100000 : ℝ))) T‖ ≤ T ^ (99 / 100 : ℝ) := by
    rw [smoothedMoebiusSum_eq_contour χ hh hh1 hTpos]
    exact norm_moebius_contour_le χ hχ hT hq
  have herr := (norm_smoothedMoebiusSum_sub_le χ hh.le hTpos).trans
    (Erdos287.mobius_smoothing_endpoint_budget hT)
  have htriangle := norm_le_norm_sub_add (moebiusSum χ T)
    (smoothedMoebiusSum χ (T ^ (-(1 / 100000 : ℝ))) T)
  rw [norm_sub_rev] at htriangle
  apply le_trans _ (Erdos287.mobius_combined_error_budget hT)
  linarith

/-- Source statement with the finite Möbius-character sum written out. -/
theorem moebius_partialSum_bound (hχ : χ ≠ 1) {T : ℝ}
    (hT : Real.exp 1000000 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 1000000 : ℝ)) :
    ‖∑ n ∈ Icc 1 ⌊T⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤
      2000 * T ^ (1 - 1 / 100000 : ℝ) := by
  simpa [moebiusSum, moebiusTwist, mul_comm] using norm_moebiusSum_le_power χ hχ hT hq

end Erdos287.Perron
