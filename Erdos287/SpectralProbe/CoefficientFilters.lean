import Erdos287.SpectralProbe.ExceptionalNorm

/-! Exact carrier restrictions and quadratic partitions of the actual exceptional Fourier mass. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def bandCoefficientAt {N : ℕ} (hN : 0 < N) (U : ℝ) (n : ℤ) : Lp ℂ 2 (quotientArea N) :=
  if hn : n ≠ 0 then bandRadialCoefficient hN U n hn else 0

lemma bandCoefficientVector_eq_sum {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    bandCoefficientVector hN U I a hn0 = ∑ n ∈ I, a n • bandCoefficientAt hN U n := by
  classical
  unfold bandCoefficientVector
  calc
    _ = ∑ n : I, a n • bandCoefficientAt hN U n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [bandCoefficientAt, dif_pos (hn0 n n.property)]
    _ = _ := by rw [Finset.sum_coe_sort I (fun n => a n • bandCoefficientAt hN U n)]

lemma bandCoefficientVector_filter {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (P : ℤ → Prop) [DecidablePred P] :
    bandCoefficientVector hN U I (fun n => if P n then a n else 0) hn0 =
      bandCoefficientVector hN U (I.filter P) a (fun n hn => hn0 n (Finset.mem_filter.mp hn).1) := by
  classical
  rw [bandCoefficientVector_eq_sum, bandCoefficientVector_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> simp only [zero_smul]

theorem exceptionalSurfaceMass_filter {N : ℕ} (hN : 0 < N) (U Y : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (P : ℤ → Prop) [DecidablePred P] :
    exceptionalSurfaceMass hN U Y I (fun n => if P n then a n else 0) hn0 =
      exceptionalSurfaceMass hN U Y (I.filter P) a (fun n hn => hn0 n (Finset.mem_filter.mp hn).1) := by
  unfold exceptionalSurfaceMass
  have he : (fun n => star (if P n then a n else 0)) =
      (fun n => if P n then star (a n) else 0) := by
    funext n
    split_ifs <;> simp
  rw [he, bandCoefficientVector_filter]

/-- The original mass splits along any actual partition of its integer Fourier carrier. -/
theorem exceptionalSurfaceMass_partition_le {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (P : ℤ → Prop) [DecidablePred P] :
    exceptionalSurfaceMass hN U Y I a hn0 ≤
      2 * exceptionalSurfaceMass hN U Y (I.filter P) a (fun n hn => hn0 n (Finset.mem_filter.mp hn).1) +
      2 * exceptionalSurfaceMass hN U Y (I.filter (fun n => ¬P n)) a
        (fun n hn => hn0 n (Finset.mem_filter.mp hn).1) := by
  classical
  have he : a = fun n => (if P n then a n else 0) + (if ¬P n then a n else 0) := by
    funext n
    by_cases hn : P n <;> simp [hn]
  have hh := exceptionalSurfaceMass_add_le hN U hU Y hY I
    (fun n => if P n then a n else 0) (fun n => if ¬P n then a n else 0) hn0
  rw [← he, exceptionalSurfaceMass_filter, exceptionalSurfaceMass_filter] at hh
  exact hh

theorem exceptionalRealMean_filter (L U Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (P : ℤ → Prop) [DecidablePred P] :
    exceptionalRealMean L U Y I (fun n => if P n then a n else 0) hn0 =
      exceptionalRealMean L U Y (I.filter P) a (fun n hn => hn0 n (Finset.mem_filter.mp hn).1) := by
  unfold exceptionalRealMean
  apply Finset.sum_congr rfl
  intro N hN
  exact exceptionalSurfaceMass_filter _ U Y I a hn0 P

theorem exceptionalRealMean_partition_le (L U : ℝ) (hU : 1 / 4 ≤ U) (Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (P : ℤ → Prop) [DecidablePred P] :
    exceptionalRealMean L U Y I a hn0 ≤
      2 * exceptionalRealMean L U Y (I.filter P) a (fun n hn => hn0 n (Finset.mem_filter.mp hn).1) +
      2 * exceptionalRealMean L U Y (I.filter (fun n => ¬P n)) a
        (fun n hn => hn0 n (Finset.mem_filter.mp hn).1) := by
  classical
  unfold exceptionalRealMean
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun N hN => exceptionalSurfaceMass_partition_le _ U hU Y hY I a hn0 P)

end
end Erdos287.SpectralProbe
