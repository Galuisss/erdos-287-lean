import Erdos287.FactorableUpper.LogEncoding

/-! The half-integer threshold makes every integer Rosser support test exact. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset Real

theorem nat_lt_half_ceil_iff (n : ℕ) (D : ℝ) :
    (n : ℝ) < (⌈D⌉₊ : ℝ) - 1 / 2 ↔ (n : ℝ) < D := by
  constructor
  · intro hn
    apply Nat.lt_ceil.mp
    by_contra h
    have hle : ⌈D⌉₊ ≤ n := Nat.le_of_not_gt h
    have hcast : (⌈D⌉₊ : ℝ) ≤ n := by exact_mod_cast hle
    linarith
  · intro hn
    have hnat : n + 1 ≤ ⌈D⌉₊ := Nat.add_one_le_ceil_iff.mpr hn
    have hcast : (n : ℝ) + 1 ≤ ⌈D⌉₊ := by exact_mod_cast hnat
    linarith

private theorem half_log_gap {u v N : ℝ} (hu : 0 < u) (hv : 0 < v) (hN : 0 < N)
    (hgap : u + 1 / 2 ≤ v) (hvN : v ≤ 2 * N) : 1 / (4 * N) ≤ log v - log u := by
  have hlog : 0 ≤ log v - log u := sub_nonneg.mpr (log_le_log hu (by linarith))
  have hr := one_sub_inv_le_log_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne', inv_div] at hr
  have hm := mul_le_mul_of_nonneg_right hr hv.le
  have heq : (1 - u / v) * v = v - u := by field_simp
  rw [heq] at hm
  have hbig := mul_le_mul_of_nonneg_left hvN hlog
  apply (div_le_iff₀ (by positivity : 0 < 4 * N)).mpr
  nlinarith

theorem logarithmic_half_gap {u v N : ℝ} (hu : 0 < u) (hv : 0 < v) (hN : 0 < N)
    (hgap : u + 1 / 2 ≤ v) (hvN : v ≤ 2 * N) : 1 / (4 * N) ≤ log v - log u :=
  half_log_gap hu hv hN hgap hvN

theorem nat_log_half_ceil_gap {D N : ℝ} (hD : 1 < D) (hDN : D ≤ N) {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) ≤ log ((⌈D⌉₊ : ℝ) - 1 / 2) - 1 / (4 * N) ∨
      log ((⌈D⌉₊ : ℝ) - 1 / 2) + 1 / (4 * N) ≤ log (n : ℝ) := by
  let C := ⌈D⌉₊
  have hC2 : 2 ≤ C := Nat.add_one_le_ceil_iff.mpr (by simpa using hD)
  have hCR : (2 : ℝ) ≤ C := by exact_mod_cast hC2
  have hC0 : (0 : ℝ) < C := by linarith
  have hhalf : 0 < (C : ℝ) - 1 / 2 := by linarith
  have hN0 : 0 < N := by linarith
  have hCbound : (C : ℝ) ≤ 2 * N := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ D by linarith)
    change (C : ℝ) < D + 1 at hc
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hnC : n < C
  · have hnc : (n : ℝ) + 1 ≤ C := by exact_mod_cast Nat.succ_le_of_lt hnC
    have hg := half_log_gap hn0 hhalf hN0 (by linarith)
      (show (C : ℝ) - 1 / 2 ≤ 2 * N by linarith)
    left
    change log (n : ℝ) ≤ log ((C : ℝ) - 1 / 2) - 1 / (4 * N)
    linarith
  · have hcn : (C : ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_gt hnC
    have hg := half_log_gap hhalf hC0 hN0 (by linarith) hCbound
    have hm := log_le_log hC0 hcn
    right
    change log ((C : ℝ) - 1 / 2) + 1 / (4 * N) ≤ log (n : ℝ)
    linarith

theorem codeLinear_rosser_test {ι : Type*} [Fintype ι] (J : ℕ) (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) {D N : ℝ} (hD : 1 < D) (hDN : D ≤ N)
    (hJ : ((∑ i, a i : ℕ) : ℝ) < (J : ℝ) / (4 * N)) :
    codeLinear J a p ≤ ⌊(J : ℝ) * log ((⌈D⌉₊ : ℝ) - 1 / 2)⌋₊ ↔
      ((∏ i, p i ^ a i : ℕ) : ℝ) < D := by
  have hprod : 0 < ∏ i, p i ^ a i := prod_pos (fun i _ => pow_pos (by have := hp i; omega) _)
  have hprodR : (0 : ℝ) < (∏ i, p i ^ a i : ℕ) := by exact_mod_cast hprod
  have hceil : 2 ≤ ⌈D⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hD)
  have hceilR : (2 : ℝ) ≤ ⌈D⌉₊ := by exact_mod_cast hceil
  have hhalf : 0 < (⌈D⌉₊ : ℝ) - 1 / 2 := by linarith
  have hgap := nat_log_half_ceil_gap hD hDN hprod
  have hlinear := logLinear_eq_log_product a p hp
  have hbound : ((∑ i, a i : ℕ) : ℝ) < (J : ℝ) * (1 / (4 * N)) := by
    simpa only [mul_one_div] using hJ
  have hN0 : 0 < N := by linarith
  have hδ : (0 : ℝ) < 1 / (4 * N) := by positivity
  have hb := codeLinear_le_floor_iff J a p hp
    (log_nonneg (by linarith : 1 ≤ (⌈D⌉₊ : ℝ) - 1 / 2))
    hδ hbound
    (by simpa only [hlinear] using hgap)
  rwa [hlinear, log_lt_log_iff hprodR hhalf, nat_lt_half_ceil_iff] at hb

end

end Erdos287.FactorableUpper
