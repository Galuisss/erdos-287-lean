import Erdos287.SpectralProbe.ExceptionalScale
import Mathlib.Order.Interval.Finset.Nat

/-! The actual level-averaged surface exceptional mass and its fixed-level fallback. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Actual spectral masses over the integer levels `L < N ≤ 2L`. -/
def exceptionalMean (L : ℕ) (U Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∑ N : Finset.Ioc L (2 * L), exceptionalSurfaceMass
    (lt_of_le_of_lt (Nat.zero_le L) (Finset.mem_Ioc.mp N.property).1) U Y I a hn0

lemma exceptionalMean_nonneg (L : ℕ) (U : ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : 0 ≤ exceptionalMean L U Y I a hn0 := by
  apply Finset.sum_nonneg
  intro N hN
  exact exceptionalSurfaceMass_nonneg _ U hY I a hn0

lemma exceptionalMean_scale (L : ℕ) (U : ℝ) {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalMean L U Z I a hn0 ≤ (max 1 (Z / Y)) ^ (7 / 32 : ℝ) * exceptionalMean L U Y I a hn0 := by
  unfold exceptionalMean
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun N hN => exceptionalSurfaceMass_scale _ U hY hZ I a hn0)

theorem exceptionalMean_fixed_bound {L : ℕ} (hL : 0 < L) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    exceptionalMean L U Y I a hn0 ≤
      100000000 * ((L : ℝ) + P) * (max 1 (Y * P / L)) ^ (7 / 32 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  let G := (max 1 (Y * P / L)) ^ (7 / 32 : ℝ)
  let A := ∑ n ∈ I, ‖a n‖ ^ 2
  have hG : 0 ≤ G := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hA : 0 ≤ A := Finset.sum_nonneg (fun n _ => sq_nonneg ‖a n‖)
  have hterm (N : Finset.Ioc L (2 * L)) : exceptionalSurfaceMass
      (lt_of_le_of_lt (Nat.zero_le L) (Finset.mem_Ioc.mp N.property).1) U Y I a hn0 ≤
        100000000 * G * (1 + P / L) * A := by
    have hNL : (L : ℝ) ≤ N.val := by exact_mod_cast (Finset.mem_Ioc.mp N.property).1.le
    have hN : 0 < N.val := lt_of_le_of_lt (Nat.zero_le L) (Finset.mem_Ioc.mp N.property).1
    have hN0 : (0 : ℝ) < N.val := by exact_mod_cast hN
    have hratio := div_le_div_of_nonneg_left (mul_pos hY hP).le hL0 hNL
    have hratioP := div_le_div_of_nonneg_left hP.le hL0 hNL
    have hp := Real.rpow_le_rpow (le_trans zero_le_one (le_max_left 1 (Y * P / N.val)))
      (max_le_max_left 1 hratio) (by norm_num : (0 : ℝ) ≤ 7 / 32)
    have hh := fixed_exceptional_surface_growth_bound hN U hU I a hP hY hn0 hnP
    have hprod := mul_le_mul hp (add_le_add_left hratioP 1) (by positivity) hG
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 100000000)) hA
    apply hh.trans
    convert hm using 1 <;> ring
  calc
    _ ≤ ∑ N : Finset.Ioc L (2 * L), 100000000 * G * (1 + P / L) * A :=
      Finset.sum_le_sum (fun N _ => hterm N)
    _ = _ := by
      have hc : 2 * L - L = L := by omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ioc, hc, nsmul_eq_mul]
      change (L : ℝ) * (100000000 * G * (1 + P / L) * A) = 100000000 * ((L : ℝ) + P) * G * A
      field_simp [hL0.ne']

end
end Erdos287.SpectralProbe
