import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Frequency
import Erdos287.RootDistributionReduction.ModerateTypeI.HighSchwartzBudget
import Erdos287.DivisorPointwise.Powers

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set Finset MeasureTheory
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIJointSchwartz_low_l1_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (a : ℕ) (ha : a ≤ 2) (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (X Z v : ℝ) (hMv : (M : ℝ) * |v| ≤ Y) :
    (M : ℝ) ^ a *
      (∫ u : ℝ, ‖iteratedDeriv a (typeIJointSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
        j i (M - 1) (2 * M - 1) (by omega) X Z v : ℝ → ℂ) u‖) ≤
      M * N ^ (2 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hwM := typeILongWidth_pos hN0 (show 0 < M by omega)
  let ψ := typeIJointSchwartz DICutoff.order hwM (typeILongWidth N Y) j i (M - 1) (2 * M - 1) (by omega) X Z v
  have hint := (schwartz_iteratedDeriv_integrable ψ a).norm.const_mul ((M : ℝ) ^ a)
  have hz : ∀ u : ℝ, u ∉ Set.Icc ((M - 1 : ℕ) : ℝ) ((2 * M - 1 : ℕ) : ℝ) →
      (M : ℝ) ^ a * ‖iteratedDeriv a (ψ : ℝ → ℂ) u‖ = 0 := by
    intro u hu
    rw [typeIJointSchwartz_derivative_zero_outside _ _ hwM _ _ _ _ _ (by omega) _ _ _ _ hu, norm_zero, mul_zero]
  have hlen : ((2 * M - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ) = M := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [← integral_const_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Set.Icc ((M - 1 : ℕ) : ℝ) ((2 * M - 1 : ℕ) : ℝ),
        N ^ (2 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
      apply setIntegral_mono_on hint.integrableOn (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro u hu
      apply (typeIJointSchwartz_high_derivative_M26 hN M Y hM hY a
        (ha.trans (by norm_num [DICutoff.order])) j i (M - 1) (2 * M - 1)
        le_rfl hR X Z v u hMv).trans
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
        (by have hac : (a : ℝ) ≤ 2 := by exact_mod_cast ha
            have hη : 0 ≤ typeISmoothingExponent := by norm_num [typeISmoothingExponent]
            nlinarith)
    _ = _ := by simp [Real.volume_Icc, hlen]

theorem unitRamanujanSchwartzFrequency_joint_l1_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (X Z v : ℝ) (hMv : (M : ℝ) * |v| ≤ Y) (q w : ℕ) [NeZero q]
    (hq : (q : ℝ) ≤ N ^ (3 : ℕ)) (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖unitRamanujanSchwartzFrequency
      (typeIJointSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
        j i (M - 1) (2 * M - 1) (by omega) X Z v) q w h‖) ≤
      N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) / q.totient := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hzero := typeIJointSchwartz_low_l1_M26 hN M Y hM hY 0 (by omega) j i hR X Z v hMv
  simp only [pow_zero, iteratedDeriv_zero, one_mul] at hzero
  have htwo := typeIJointSchwartz_low_l1_M26 hN M Y hM hY 2 le_rfl j i hR X Z v hMv
  apply (unitRamanujanSchwartzFrequency_l1 _ hM0 (by positivity) hzero htwo q w S hS).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hτ := divisor_pow_le_tiny_rpow_M26 hN (NeZero.pos q) hq
    (show 2 ≤ sieveDimension from (by norm_num : 2 ≤ 26).trans sieveDimension_ge_26)
  have hc : (20 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (20 : ℝ) ≤ 10 ^ 200).trans (fixed_large_log_derivative_constant_M26 hN)
  calc
    _ ≤ N ^ DITail.omega * N ^ (2 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
        N ^ (1 / (10 : ℝ) ^ 18) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hτ (by positivity) (by positivity)
    _ = N ^ (2 * typeISmoothingExponent + 4 * DITail.omega) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      norm_num [DITail.omega]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent, DITail.omega])

theorem unitRamanujanSchwartzFrequency_joint_sum_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (X Z : ℝ) (v q : ℕ) [NeZero q] (hMv : (M : ℝ) * v ≤ Y)
    (hq : (q : ℝ) ≤ N ^ (3 : ℕ)) (H : ℝ) :
    ‖∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
      unitRamanujanSchwartzFrequency (typeIJointSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
        j i (M - 1) (2 * M - 1) (by omega) X Z v) q v h‖ ≤
      N ^ (30 * typeISmoothingExponent + 20 * DITail.omega) / q.totient := by
  apply (norm_sum_le _ _).trans
  exact unitRamanujanSchwartzFrequency_joint_l1_M26 hN M Y hM hY j i hR X Z v
    (by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ v from Nat.cast_nonneg v)] using hMv) q v hq _
    (fun h hh ↦ ne_of_mem_erase hh)

end

end Erdos287.PairPrimeMoment
