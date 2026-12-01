import Erdos287.ProgressionDivisors.GcdMean

/-! The fully explicit divisor moment in an arbitrary natural arithmetic progression. -/

namespace Erdos287.ProgressionDivisors

open scoped Classical

theorem small_divisor_set {cap : ℝ} (hcap : 0 ≤ cap) {n : ℕ} (hn : 0 < n) :
    n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ cap) =
      (Finset.Icc 1 ⌊cap⌋₊).filter (fun d => d ∣ n) := by
  ext d
  constructor
  · intro hd
    have hh := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hh.1, Nat.le_floor hh.2⟩,
      Nat.dvd_of_mem_divisors hh.1⟩
  · intro hd
    have hh := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hh.2, hn.ne'⟩,
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hh.1).2).trans (Nat.floor_le hcap)⟩

theorem sum_small_divisors_eq {cap : ℝ} (hcap : 0 ≤ cap) (P : Finset ℕ)
    (hP : ∀ n ∈ P, 0 < n) (F : ℕ → ℝ) :
    (∑ n ∈ P, ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ cap), F d) =
      ∑ d ∈ Finset.Icc 1 ⌊cap⌋₊, F d * ((P.filter (fun n => d ∣ n)).card : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ P, ∑ d ∈ Finset.Icc 1 ⌊cap⌋₊, if d ∣ n then F d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [small_divisor_set hcap (hP n hn), Finset.sum_filter]
    _ = ∑ d ∈ Finset.Icc 1 ⌊cap⌋₊, ∑ n ∈ P, if d ∣ n then F d else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _hd
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_comm _ _

/-- Explicit progression divisor moment with the grouping order kept as a natural parameter. -/
theorem progression_divisor_moment (N Y q m h : ℕ) [NeZero q] (a : ZMod q)
    {X α : ℝ} (hX : 2 ≤ X) (hα : 0 < α) (hα' : α ≤ 1)
    (hm : 4 / α < (m : ℝ)) (hupper : ((N + Y : ℕ) : ℝ) ≤ X)
    (hdensity : X ^ α ≤ (Y : ℝ) / q) :
    (∑ n ∈ (Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a),
      (n.divisors.card : ℝ) ^ h) ≤
      (2 : ℝ) ^ (1 + 4 * h / α) * ((Y : ℝ) / q) *
        (q.divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h)) := by
  classical
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let P := (Finset.Ioc N (N + Y)).filter (fun n : ℕ => (n : ZMod q) = a)
  let S := Finset.Icc 1 ⌊X ^ (α / 2)⌋₊
  let C := (2 : ℝ) ^ (4 * h / α)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcap : 0 ≤ X ^ (α / 2) := by positivity
  have hcapX : X ^ (α / 2) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : α / 2 ≤ 1)).trans_eq (Real.rpow_one _)
  have hcapα : X ^ (α / 2) ≤ X ^ α := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hP (n : ℕ) (hn : n ∈ P) : 0 < n := by
    have hh := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    omega
  have hS (d : ℕ) (hd : d ∈ S) : 0 < d ∧ (d : ℝ) ≤ X ^ (α / 2) :=
    ⟨(Finset.mem_Icc.mp hd).1,
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le hcap)⟩
  have hSX : S ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨(hS d hd).1, Nat.le_floor ((hS d hd).2.trans hcapX)⟩
  have hpoint (n : ℕ) (hn : n ∈ P) : (n.divisors.card : ℝ) ^ h ≤ C *
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X ^ (α / 2)), (d.divisors.card : ℝ) ^ (m * h)) := by
    apply divisor_pow_le_small_divisor_sum hX hα m h n hm (hP n hn)
    exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2).trans hupper
  have hcount (d : ℕ) (hd : d ∈ S) : ((P.filter (fun n => d ∣ n)).card : ℝ) ≤
      2 * (Y : ℝ) * q.gcd d / ((q : ℝ) * d) := by
    have hqd : (q : ℝ) * d ≤ Y := by
      have hh := (hS d hd).2.trans (hcapα.trans hdensity)
      have hh' := (le_div_iff₀ hqpos).mp hh
      simpa only [mul_comm] using hh'
    simpa only [P, Finset.filter_filter] using progression_divisor_card_absorbed N Y q d a (hS d hd).1 hqd
  have hsum : (∑ d ∈ S, (d.divisors.card : ℝ) ^ (m * h) * ((P.filter (fun n => d ∣ n)).card : ℝ)) ≤
      (2 * (Y : ℝ) / q) * ((q.divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h))) := by
    calc
      _ ≤ ∑ d ∈ S, (d.divisors.card : ℝ) ^ (m * h) *
          (2 * (Y : ℝ) * q.gcd d / ((q : ℝ) * d)) :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hcount d hd) (by positivity)
      _ = (2 * (Y : ℝ) / q) * (∑ d ∈ S, (d.divisors.card : ℝ) ^ (m * h) * q.gcd d / d) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _hd
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gcd_weighted_divisor_mean (m * h) q (NeZero.pos q) hX1 S hSX) (by positivity)
  calc
    _ ≤ ∑ n ∈ P, C *
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X ^ (α / 2)), (d.divisors.card : ℝ) ^ (m * h)) :=
      Finset.sum_le_sum hpoint
    _ = C * (∑ d ∈ S, (d.divisors.card : ℝ) ^ (m * h) * ((P.filter (fun n => d ∣ n)).card : ℝ)) := by
      rw [← Finset.mul_sum, sum_small_divisors_eq hcap P hP]
    _ ≤ C * ((2 * (Y : ℝ) / q) *
        ((q.divisors.card : ℝ) ^ (m * h + 1) * (1 + Real.log X) ^ (2 ^ (m * h)))) :=
      mul_le_mul_of_nonneg_left hsum hC
    _ = _ := by
      dsimp [C]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring

end Erdos287.ProgressionDivisors
