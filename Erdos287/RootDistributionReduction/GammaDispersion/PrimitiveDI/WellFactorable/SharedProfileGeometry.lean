import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.Scalar
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullProfile
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sharedWF_translation_bound {I J F D M m : ℝ}
    (hI : 0 ≤ I) (hJ : 1 ≤ J) (hIF : I ≤ F) (hF : 1 ≤ F)
    (hD : 1 ≤ D) (hm : 1 ≤ m) (hM : 0 < M) (hMF : 8 * F ≤ M) :
    |(J - I) / (J * (D * M) * m)| ≤ 1 / 4 := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hab : |J - I| ≤ J + I := abs_le.mpr ⟨by linarith, by linarith⟩
  have hJF : F ≤ J * F := le_mul_of_one_le_left (zero_le_one.trans hF) hJ
  have hJle : J ≤ J * F := le_mul_of_one_le_right hJ0.le hF
  have hden : J * M ≤ J * (D * M) * m := by
    calc
      _ ≤ J * (D * M) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM.le hD) hJ0.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hm
  have h8 := mul_le_mul_of_nonneg_left hMF hJ0.le
  rw [abs_div, abs_of_pos (by positivity : 0 < J * (D * M) * m)]
  apply (div_le_iff₀ (by positivity : 0 < J * (D * M) * m)).mpr
  nlinarith only [hab, hIF, hJF, hJle, hden, h8]

theorem sharedWF_profile_interval_upper {M C C₀ s S : ℝ}
    (hM : 0 ≤ M) (hC₀ : 0 < C₀) (hS : 0 < S) (hC : C₀ ≤ C) (hs : S ≤ s) :
    6 * M / (C * s) ≤ 6 * M / (C₀ * S) := by
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hC₀ hS)
    (mul_le_mul hC hs hS.le (hC₀.le.trans hC))

attribute [local irreducible] sieveDimension M26 DICutoff.order
  preSieveModulus preSieveCutoff zeroModeFixedModulus actualSharedIntegerMain actualSharedStaticPeriod

theorem actualShared_translation_small_M26 {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M)
    (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M) (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    |(actualSharedIntegerMain A e : ℝ) /
      ((A.primeSlopes (e (.inl 1)) : ℝ) * ((d : ℝ) * M) * m)| ≤ 1 / 4 := by
  let F : ℝ := zeroModeFixedModulus A (e (.inl 0))
  have hF := sharedMixed_fixed_scale_M26 A e hD hN
  have hF1 : (1 : ℝ) ≤ F := by
    change (1 : ℝ) ≤ (zeroModeFixedModulus A (e (.inl 0)) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (zeroModeFixedModulus_pos A (e (.inl 0)))
  have hIF : (A.primeSlopes (e (.inl 0)) : ℝ) ≤ F := by
    dsimp only [F]
    rw [zeroModeFixedModulus]
    exact_mod_cast Nat.le_mul_of_pos_right _ (preSieveModulus_pos _ _)
  have h80 : (80 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (80 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 hN)
  have h8F : 8 * F ≤ M := by
    have hh : 80 * F ≤ N ^ (2 / 3 : ℝ) := by
      calc
        _ ≤ N ^ DITail.omega * N ^ DITail.omega := mul_le_mul h80 hF (by positivity) (by positivity)
        _ = N ^ (2 * DITail.omega) := by
          rw [← Real.rpow_add (pos_of_M26_quarter_le hN)]
          congr 1
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [DITail.omega])
    linarith only [hh, hMl]
  simp only [actualSharedIntegerMain, Int.cast_sub, Int.cast_natCast]
  exact sharedWF_translation_bound (Nat.cast_nonneg _) (by exact_mod_cast A.primeSlopes_pos _)
    hIF hF1 (by exact_mod_cast hd) (by exact_mod_cast hm) hM h8F

theorem actualSharedStaticPeriod_real_factor {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}
    (i z : ActualDensityRoot A e N Aux WF 1) (s : ℕ) :
    (actualSharedStaticPeriod i z s : ℝ) = (actualSharedStaticPeriod i z 1 : ℝ) * s := by
  unfold actualSharedStaticPeriod
  simp only [Nat.cast_mul, Nat.cast_one, mul_one]

end

end Erdos287.PairPrimeMoment
