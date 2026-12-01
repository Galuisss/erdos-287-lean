import Erdos287.RootDistributionReduction.RootParameter
import Erdos287.TypeIIDeletions.Region

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients AffineDivisorMean

theorem dispersionProgression_mem (L Y u s : ℕ) (a : ℤ) (v : ℕ) :
    v ∈ dispersionProgression L Y u s a ↔
      v ∈ Finset.Ioc L (L + Y) ∧ ((u * v : ℕ) : ZMod s) = (a : ZMod s) :=
  by
    letI : DecidableEq (ZMod s) := ZMod.decidableEq s
    exact Finset.mem_filter

attribute [local irreducible] sieveDimension M26

theorem root_quotient_values_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i j : Fin sieveDimension)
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
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let C := N ^ (1 / 1000 : ℝ)
  have hC2 : 2 ≤ C := (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have hC_le_N : C ≤ N := (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N)
  have hN2 : 2 ≤ N := hC2.trans hC_le_N
  have hD_le : (A.modulus : ℝ) ≤ C := by
    have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
    have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by exact_mod_cast preSieveModulus_pos _ _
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

theorem root_dispersion_affine_value {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (u s v : ℕ) (l : Fin n) :
    dispersionValue (fun l ↦ A.primeSlopes (e (.inr l)))
      (fun l ↦ scaledPrimeVariableIntercept A (e (.inl 0)) (e (.inl 1)) (e (.inr l)))
      u s (templateRootDifference A (e (.inl 0)) (e (.inl 1))) v (.inr l) =
        scaledPrimeVariableValue A (e (.inl 0)) (e (.inl 1)) (e (.inr l)) (u * v) := by
  simp only [dispersionValue, Sum.elim_inr, scaledPrimeVariableValue, Nat.cast_mul]
  ring

end

end Erdos287.PairPrimeMoment
