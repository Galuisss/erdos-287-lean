import Erdos287.RootDistributionReduction.PrincipalUnitWindow
import Erdos287.RootDistributionReduction.PrincipalRootBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment
open _root_.BombieriVinogradov.WeightedBombieriVinogradov

theorem psiProgression_error_le_primeError (q c T : ℕ) [NeZero q] (hc : c.Coprime q)
    (hT : Real.exp 128 ≤ (T : ℝ)) (hq : q ≤ T) :
    |psiProgression T q (c : ZMod q) - (T : ℝ) / q.totient| ≤ primeProgressionError T := by
  have hh := psiProgression_error_bound c hc hT (by exact_mod_cast hq)
  rw [Nat.floor_natCast] at hh
  apply hh.trans
  unfold primeProgressionError
  have hT1 : (1 : ℝ) ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 128)).trans hT
  have hlog := Real.log_nonneg hT1
  have he : 0 ≤ 2 * Real.sqrt (T : ℝ) * Real.log T := by positivity
  linarith only [he]

theorem rootPsiWindow_error_le_primeError (q c X Y : ℕ) [NeZero q] (hc : c.Coprime q)
    (hX : Real.exp 128 ≤ (X : ℝ)) (hq : q ≤ X) (hXY : X ≤ Y) :
    |(∑ m ∈ Ioc X Y, if (c : ZMod q) = (m : ZMod q) then (ArithmeticFunction.vonMangoldt m : ℝ) else 0) -
      ((Y : ℝ) - X) / q.totient| ≤ primeProgressionError X + primeProgressionError Y := by
  rw [← psiProgression_sub_eq_Ioc q (c : ZMod q) hXY]
  have he (a b x y d : ℝ) : a - b - (y - x) / d = (a - y / d) - (b - x / d) := by ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add
    (psiProgression_error_le_primeError q c Y hc (hX.trans (by exact_mod_cast hXY)) (hq.trans hXY))
    (psiProgression_error_le_primeError q c X hc hX hq)).trans_eq (by ring))

attribute [local irreducible] sieveDimension M26

theorem rootUnitMangoldtWindow_bound_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q c X Y : ℕ) [NeZero q] (hc : c.Coprime q)
    (hq : (q : ℝ) ≤ N ^ (11 / 20 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    |rootUnitMangoldtWindow q c X Y| ≤ N ^ (974 / 1000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hqX : q ≤ X := by
    exact_mod_cast hq.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (11 / 20 : ℝ) ≤ 1)).trans
      ((Real.rpow_one N).le.trans hNX))
  have hexp : Real.exp 128 ≤ (X : ℝ) := by
    have hv := log_scale_lower_M26 hN
    exact ((Real.le_log_iff_exp_le hN0).mp (by linarith only [hv] : (128 : ℝ) ≤ Real.log N)).trans hNX
  have hpsi := (rootPsiWindow_error_le_primeError q c X Y hc hexp hqX hXY).trans
    (primeProgressionError_sum_scale_M26 A hD hN X Y hNX hXY hYN)
  have hprincipal := unitMangoldtWindow_scale_error_M26 A hD hN q X Y hq hNX hXY hYN
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hdiv : |(unitMangoldtWindow q X Y - ((Y : ℝ) - X)) / (q.totient : ℝ)| ≤ N ^ (973 / 1000 : ℝ) := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hφ)]
    exact (div_le_self (abs_nonneg _) hφ).trans hprincipal
  have he := rootMangoldtWindow_unit_center q c X Y
  have hid : rootUnitMangoldtWindow q c X Y =
      ((∑ m ∈ Ioc X Y, if (c : ZMod q) = (m : ZMod q) then (ArithmeticFunction.vonMangoldt m : ℝ) else 0) -
        ((Y : ℝ) - X) / q.totient) - (unitMangoldtWindow q X Y - ((Y : ℝ) - X)) / (q.totient : ℝ) := by
    linarith only [he]
  rw [hid]
  apply (abs_sub _ _).trans
  have htwo : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) :=
    (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  calc
    _ ≤ 2 * N ^ (973 / 1000 : ℝ) := by linarith only [hpsi, hdiv]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (973 / 1000 : ℝ) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num

end

end Erdos287.PairPrimeMoment
