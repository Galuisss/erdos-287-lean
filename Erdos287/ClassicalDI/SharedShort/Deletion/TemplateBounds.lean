import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Start
import Erdos287.RootDistributionReduction.RootRegionValues

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem smallScale_large {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (40000000000000 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := by
  apply Real.le_rpow_of_log_le (Threshold.pos_of_quarter_le hN)
  have hh := Generic.log_ge_one_e24_of_quarter hN
  have hl := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 40000000000000)
  nlinarith

theorem fixed_scale_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 100 * A.modulus * SieveModel.modulus A * sieveDimension ≤ N ^ (1 / 1000 : ℝ) := by
  apply (Dispersion.fixedTemplateBase_le_omega A hD hN).trans
  exact Real.rpow_le_rpow_of_exponent_le (Generic.one_lt_of_M26_quarter_le hN).le (by norm_num)

theorem scaledPrimeVariableValue_cube_bound_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i j l : Fin sieveDimension)
    {M : ℕ} (hM : A.primeSlopes j ≤ M) (hMN : (M : ℝ) ≤ N ^ (2 : ℕ)) :
    ((scaledPrimeVariableValue A i j l M).natAbs : ℝ) ≤ N ^ (3 : ℕ) := by
  let C := N ^ (1 / 1000 : ℝ)
  have hN0 := Generic.pos_of_M26_quarter_le hN
  have hN1 := (Generic.one_lt_of_M26_quarter_le hN).le
  have hC0 : 0 ≤ C := Real.rpow_nonneg hN0.le _
  have hC2 : 2 ≤ C := (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (smallScale_large hN)
  have hW1 : (1 : ℝ) ≤ SieveModel.modulus A := by exact_mod_cast SieveModel.modulus_pos A
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hDsmall : (A.modulus : ℝ) ≤ C := by
    apply le_trans _ (fixed_scale_M26 A hD hN)
    calc
      _ = 1 * (A.modulus : ℝ) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have hCsq : C ≤ N ^ (2 : ℕ) := by
    calc
      _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = _ := Real.rpow_natCast N 2
  calc
    _ ≤ (A.modulus : ℝ) * M + (A.modulus : ℝ) ^ 2 := by exact_mod_cast scaledPrimeVariableValue_natAbs_le A i j l hM
    _ ≤ C * N ^ (2 : ℕ) + C ^ 2 := by gcongr
    _ ≤ C * N ^ (2 : ℕ) + C * N ^ (2 : ℕ) := by
      gcongr
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hCsq hC0
    _ = 2 * C * N ^ (2 : ℕ) := by ring
    _ ≤ C * C * N ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hC0) (by positivity)
    _ = N ^ ((1 / 1000 : ℝ) + 1 / 1000 + 2) := by
      dsimp [C]
      rw [← Real.rpow_add hN0, ← Real.rpow_natCast N 2, ← Real.rpow_add hN0]
      norm_num
    _ ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = _ := Real.rpow_natCast N 3



theorem root_quotient_values_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i j : Fin sieveDimension)
    {m s : ℕ} (hs : 0 < s) (hmj : A.primeSlopes j ≤ m) (hmN : (m : ℝ) ≤ N ^ (2 : ℕ))
    (hmod : (m : ZMod s) = (templateRootDifference A i j : ZMod s)) :
    0 < ((m : ℤ) - templateRootDifference A i j) / (s : ℤ) ∧
      ((((m : ℤ) - templateRootDifference A i j) / (s : ℤ)).natAbs : ℝ) ≤ N ^ (3 : ℕ) := by
  let z : ℤ := (m : ℤ) - templateRootDifference A i j
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℤ) ≤ s := by omega
  have hmZ : (A.primeSlopes j : ℤ) ≤ m := by exact_mod_cast hmj
  have hiZ : (0 : ℤ) < A.primeSlopes i := by exact_mod_cast A.primeSlopes_pos i
  have hzpos : 0 < z := by dsimp [z, templateRootDifference]; omega
  have hsz : (s : ℤ) ∣ z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd z s).mp
    simpa only [z, Int.cast_sub, Int.cast_natCast, hmod, sub_self]
  obtain ⟨a, ha⟩ := hsz
  have hapos : 0 < a := by
    by_contra hnot
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hsZ.le (le_of_not_gt hnot)
    rw [← ha] at hnonpos
    exact (not_le_of_gt hzpos) hnonpos
  have hquot : z / (s : ℤ) = a := by rw [ha, Int.mul_ediv_cancel_left _ hsZ.ne']
  have ha_le : a ≤ z := by
    have hh := mul_nonneg (sub_nonneg.mpr hs1) hapos.le
    nlinarith only [hh, ha]
  have hN0 := Generic.pos_of_M26_quarter_le hN
  have hN1 := (Generic.one_lt_of_M26_quarter_le hN).le
  let C := N ^ (1 / 1000 : ℝ)
  have hC2 : 2 ≤ C := (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (smallScale_large hN)
  have hC_le_N : C ≤ N := (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N)
  have hN2 : 2 ≤ N := hC2.trans hC_le_N
  have hD_le : (A.modulus : ℝ) ≤ C := by
    have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
    have hW1 : (1 : ℝ) ≤ SieveModel.modulus A := by exact_mod_cast SieveModel.modulus_pos A
    apply le_trans _ (fixed_scale_M26 A hD hN)
    calc
      _ = 1 * (A.modulus : ℝ) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have hDsq : (A.modulus : ℝ) ≤ N ^ (2 : ℕ) := hD_le.trans (hC_le_N.trans (by nlinarith only [hN2]))
  have hiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hj0 : (0 : ℝ) ≤ A.primeSlopes j := by positivity
  have hzR : (z : ℝ) ≤ N ^ (2 : ℕ) + A.modulus := by
    dsimp [z, templateRootDifference]
    push_cast
    nlinarith only [hmN, hiD, hj0]
  have haAbs : ((a.natAbs : ℕ) : ℝ) = (a : ℝ) := by
    have he : (a.natAbs : ℤ) = a := by rw [Int.natCast_natAbs, abs_of_nonneg hapos.le]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ℝ)) he
  change 0 < z / (s : ℤ) ∧ ((z / (s : ℤ)).natAbs : ℝ) ≤ _
  rw [hquot, haAbs]
  refine ⟨hapos, ?_⟩
  calc
    (a : ℝ) ≤ z := by exact_mod_cast ha_le
    _ ≤ N ^ (2 : ℕ) + A.modulus := hzR
    _ ≤ 2 * N ^ (2 : ℕ) := by linarith only [hDsq]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hN2 (sq_nonneg N)]

end
end Erdos287.ClassicalDI.SharedShort.Deletion
