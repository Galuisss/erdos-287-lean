import Erdos287.ClassicalDI.SharedShort.Native.RootBoxSourceEnergy
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedProfileGeometry

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section
open PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus actualSharedIntegerMain actualSharedStaticPeriod

theorem actualShared_translation_small_M0 {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N M : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M)
    (hMl : N ^ (2 / 3 : ℝ) / 10 ≤ M) (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    |(actualSharedIntegerMain A e : ℝ) /
      ((A.primeSlopes (e (.inl 1)) : ℝ) * ((d : ℝ) * M) * m)| ≤ 1 / 4 := by
  let F : ℝ := Dispersion.zeroModeFixedModulus A (e (.inl 0))
  have hF : F ≤ N ^ DITail.omega := by
    simpa only [F, Dispersion.zeroModeFixedModulus, Nat.cast_mul, DITail.omega] using Dispersion.fixed_modulus_le_omega A hD hN (e (.inl 0))
  have hF1 : (1 : ℝ) ≤ F := by
    change (1 : ℝ) ≤ (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Dispersion.zeroModeFixedModulus_pos A (e (.inl 0)))
  have hIF : (A.primeSlopes (e (.inl 0)) : ℝ) ≤ F := by
    dsimp only [F]
    rw [Dispersion.zeroModeFixedModulus]
    exact_mod_cast Nat.le_mul_of_pos_right _ (SieveModel.modulus_pos A)
  have h80 : (80 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (80 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hN))
  have h8F : 8 * F ≤ M := by
    have hh : 80 * F ≤ N ^ (2 / 3 : ℝ) := by
      calc
        _ ≤ N ^ DITail.omega * N ^ DITail.omega := mul_le_mul h80 hF (by positivity) (by positivity)
        _ = N ^ (2 * DITail.omega) := by
          rw [← Real.rpow_add (Threshold.pos_of_quarter_le hN)]
          congr 1
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le (by norm_num [DITail.omega])
    linarith only [hh, hMl]
  simp only [actualSharedIntegerMain, Int.cast_sub, Int.cast_natCast]
  exact sharedWF_translation_bound (Nat.cast_nonneg _) (by exact_mod_cast A.primeSlopes_pos _)
    hIF hF1 (by exact_mod_cast hd) (by exact_mod_cast hm) hM h8F

theorem actualSharedStaticPeriod_real_factor {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s : ℕ) :
    (actualSharedStaticPeriod i z s : ℝ) = (actualSharedStaticPeriod i z 1 : ℝ) * s := by
  unfold actualSharedStaticPeriod
  simp only [Nat.cast_mul, Nat.cast_one, mul_one]

end

end Erdos287.ClassicalDI.SharedShort.Native
