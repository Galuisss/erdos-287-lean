import Erdos287.ClassicalDI.Dispersion.SharedSource
import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.ClassicalDI.IntervalMean.Constants
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MainCoefficient

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def nativeFixedModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) : ℝ :=
  (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℕ)

/-- The actual class fixed modulus is paid by the common template scale. -/
theorem nativeFixedModulus_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    nativeFixedModulus A e ≤ N ^ IntervalMean.v := by
  let B := (10 : ℝ) ^ 100 * A.modulus * SieveModel.modulus A * sieveDimension
  have hB1 : 1 ≤ B := Dispersion.fixedTemplateBase_one_le A
  have hW1 : (1 : ℝ) ≤ SieveModel.modulus A := by exact_mod_cast SieveModel.modulus_pos A
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hD0 : 0 ≤ (A.modulus : ℝ) := Nat.cast_nonneg _
  have hDW : (A.modulus : ℝ) * SieveModel.modulus A ≤ B := by
    dsimp only [B]
    calc
      _ = (1 : ℝ) * A.modulus * SieveModel.modulus A * 1 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hAi : (A.primeSlopes (e (.inl 0)) : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus _)
  have hAj : (A.primeSlopes (e (.inl 1)) : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus _)
  have hAjB : (A.primeSlopes (e (.inl 1)) : ℝ) ≤ B :=
    (hAj.trans (le_mul_of_one_le_right hD0 hW1)).trans hDW
  have hAiWB : (A.primeSlopes (e (.inl 0)) : ℝ) * SieveModel.modulus A ≤ B :=
    (mul_le_mul_of_nonneg_right hAi (Nat.cast_nonneg _)).trans hDW
  calc
    _ ≤ B ^ 2 := by
      unfold nativeFixedModulus Dispersion.zeroModeFixedModulus
      simp only [Nat.cast_mul]
      nlinarith only [mul_le_mul hAjB hAiWB (by positivity) (zero_le_one.trans hB1)]
    _ ≤ B ^ (1000 : ℕ) := pow_le_pow_right₀ hB1 (by norm_num)
    _ = Dispersion.fixedTemplateScale A := rfl
    _ ≤ _ := Dispersion.fixedTemplateScale_le_omega A hD hN

theorem native_main_ne_zero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) : Native.actualSharedIntegerMain A e ≠ 0 := by
  intro h
  have hs : A.primeSlopes (e (.inl 1)) = A.primeSlopes (e (.inl 0)) := by
    apply Int.ofNat.inj
    exact sub_eq_zero.mp h
  have he := e.injective (sharedWF_primeSlopes_injective A hs)
  have h10 : (1 : Fin 2) = 0 := Sum.inl.inj he
  have hn := congrArg Fin.val h10
  omega

theorem native_main_frequency_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {sign : ℤ} (habs : sign.natAbs = 1) :
    ((sign * Native.actualSharedIntegerMain A e).natAbs : ℝ) ≤ nativeFixedModulus A e := by
  have hW := SieveModel.modulus_pos A
  have hAi := A.primeSlopes_pos (e (.inl 0))
  have hAj := A.primeSlopes_pos (e (.inl 1))
  have hAiF : A.primeSlopes (e (.inl 0)) ≤
      A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) := by
    apply (Nat.le_mul_of_pos_right _ hW).trans
    exact Nat.le_mul_of_pos_left _ hAj
  have hAjF : A.primeSlopes (e (.inl 1)) ≤
      A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) :=
    Nat.le_mul_of_pos_right _ (Dispersion.zeroModeFixedModulus_pos A _)
  have hn : (sign * Native.actualSharedIntegerMain A e).natAbs ≤
      A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) := by
    rw [Int.natAbs_mul, habs, one_mul]
    unfold Native.actualSharedIntegerMain
    omega
  unfold nativeFixedModulus
  exact_mod_cast hn

end
end Erdos287.ClassicalDI.SharedShort
