import Erdos287.Perron.BoxInversion
import Erdos287.Perron.WeightError
import Erdos287.PrincipalConductor

/-! Genuine Mangoldt character sums and finite endpoint errors. -/

noncomputable section

open Complex Real MeasureTheory Filter Topology Finset

namespace Erdos287.MangoldtPerron

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def mangoldtTwist (n : ℕ) : ℂ := χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

def psi (x : ℝ) : ℂ := ∑ n ∈ Icc 1 ⌊x⌋₊, mangoldtTwist χ n

def smoothedPsi (h x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x * Real.exp (4 * h)⌋₊,
    mangoldtTwist χ n * (Perron.boxWeight h 4 (n / x) : ℂ)

lemma norm_mangoldtTwist_le_log (n : ℕ) : ‖mangoldtTwist χ n‖ ≤ Real.log n := by
  rw [mangoldtTwist, norm_mul, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc ‖χ n‖ * ArithmeticFunction.vonMangoldt n ≤ 1 * ArithmeticFunction.vonMangoldt n :=
         mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
       _ ≤ Real.log n := by simpa using (ArithmeticFunction.vonMangoldt_le_log (n := n))

lemma norm_smoothedPsi_sub_le {h x : ℝ} (hh : 0 ≤ h) (hx : 1 ≤ x) :
    ‖smoothedPsi χ h x - psi χ x‖ ≤
      Real.log (x * Real.exp (4 * h)) * (x * (Real.exp (4 * h) - 1) + 1) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hY : x ≤ x * Real.exp (4 * h) :=
    le_mul_of_one_le_right hxpos.le (Real.one_le_exp (by positivity))
  have hA : 0 ≤ Real.log (x * Real.exp (4 * h)) := Real.log_nonneg (hx.trans hY)
  have ha : ∀ n ∈ Icc 1 ⌊x * Real.exp (4 * h)⌋₊,
      ‖mangoldtTwist χ n‖ ≤ Real.log (x * Real.exp (4 * h)) := by
    intro n hn
    apply (norm_mangoldtTwist_le_log χ n).trans
    apply Real.log_le_log
    · exact_mod_cast (zero_lt_one.trans_le (mem_Icc.mp hn).1)
    · have hnY : (n : ℝ) ≤ ⌊x * Real.exp (4 * h)⌋₊ := by exact_mod_cast (mem_Icc.mp hn).2
      exact hnY.trans (Nat.floor_le (hxpos.le.trans hY))
  have hone : ∀ n ∈ Icc 1 ⌊x⌋₊, Perron.boxWeight h 4 ((n : ℝ) / x) = 1 := by
    intro n hn
    apply Perron.boxWeight_eq_one hh
    · apply div_pos _ hxpos
      exact_mod_cast (zero_lt_one.trans_le (mem_Icc.mp hn).1)
    · apply (div_le_one hxpos).mpr
      have hnT : (n : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (mem_Icc.mp hn).2
      exact hnT.trans (Nat.floor_le hxpos.le)
  have hb := Perron.norm_weighted_partialSum_sub_le (a := mangoldtTwist χ)
    (w := fun n : ℕ ↦ Perron.boxWeight h 4 (n / x)) hA hxpos.le hY ha
    (fun n _ ↦ Perron.boxWeight_mem_Icc h 4 _) hone
  change ‖smoothedPsi χ h x - psi χ x‖ ≤
    Real.log (x * Real.exp (4 * h)) * (x * Real.exp (4 * h) - x + 1) at hb
  convert hb using 1; ring

variable [NeZero q]

lemma smoothedPsi_eq_contour {h x : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hx : 0 < x) :
    smoothedPsi χ h x = Perron.verticalIntegral
      (fun s ↦ (x : ℂ) ^ s * (Perron.boxKernel h s ^ 4 / s) * LSeries (mangoldtTwist χ) s) 2 := by
  have ha0 : mangoldtTwist χ 0 = 0 := by simp [mangoldtTwist]
  have ha : LSeriesSummable (mangoldtTwist χ) 2 := χ.LSeriesSummable_twist_vonMangoldt (by norm_num)
  have hsum := Perron.hasSum_boxWeighted_lSeries (a := mangoldtTwist χ) ha0 ha hh hh1 hx 3
  have hfinite : ∀ n ∉ Icc 1 ⌊x * Real.exp (4 * h)⌋₊,
      mangoldtTwist χ n * (Perron.boxWeight h 4 (n / x) : ℂ) = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0, ha0]
    have hN : ⌊x * Real.exp (4 * h)⌋₊ < n := by simp only [mem_Icc, not_and_or, not_le] at hn; omega
    have hY : x * Real.exp (4 * h) < (n : ℝ) := (Nat.floor_lt (by positivity : (0 : ℝ) ≤ x * Real.exp (4 * h))).mp hN
    have hw : Perron.boxWeight h 4 (n / x) = 0 := by
      apply Perron.boxWeight_eq_zero hh.le
      rw [lt_div_iff₀ hx]
      simpa [mul_comm] using hY
    simp [hw]
  have hfiniteSum : (∑' n : ℕ, mangoldtTwist χ n * (Perron.boxWeight h 4 (n / x) : ℂ)) =
      smoothedPsi χ h x := tsum_eq_sum hfinite
  exact hfiniteSum.symm.trans hsum.tsum_eq

end Erdos287.MangoldtPerron
