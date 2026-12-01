import Erdos287.ClassicalDI.TypeI.Gram.NativeDyadic
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondZero.Native

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false

def nativeModulusIndex (d R₀ : ℕ) : ℕ := secondHRoundIndex (4 * ((d : ℝ) * R₀) ^ 2)

def nativeDeterminantIndex (A : ℤ) (R₀ H₀ : ℕ) : ℕ :=
  secondHRoundIndex (4 * (A.natAbs : ℝ) * R₀ * H₀)

theorem native_completion_supports (d R₀ H₀ : ℕ) (R H : Finset ℕ)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (Jv Jw : ℕ)
    (hVcap : 4 * ((d : ℝ) * R₀) ^ 2 ≤ secondHWindowEnd Jv)
    (hWcap : 4 * (A.natAbs : ℝ) * R₀ * H₀ ≤ secondHWindowEnd Jw) :
    typeISecondNativeModuli d R H F α β ⊆ typeISecondInitialPNats (secondHWindowEnd Jv) ∧
      typeISecondNativeFrequencies A R H F α β ⊆ DIPoisson.finiteFrequencies (secondHWindowEnd Jw) := by
  constructor
  · intro v hv
    apply (typeISecondInitialPNats_mem _ _).mpr
    have hh := (secondZero_native_moduli_bounds d R₀ R H hR F α β v hv).2
    have hr : (v : ℝ) ≤ secondHWindowEnd Jv := by nlinarith only [hh, hVcap]
    exact_mod_cast hr
  · intro w hw
    have hh := (secondZero_native_frequency_bound A R₀ H₀ R H hR hH F α β w hw).trans hWcap
    have hn : w.natAbs ≤ secondHWindowEnd Jw := by exact_mod_cast hh
    have hz : ((w.natAbs : ℕ) : ℤ) ≤ (secondHWindowEnd Jw : ℤ) := by exact_mod_cast hn
    rw [Int.natCast_natAbs] at hz
    exact mem_Icc.mpr (abs_le.mp hz)

theorem native_computed_supports (d R₀ H₀ : ℕ) (hd : 0 < d) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀)
    (R H : Finset ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (hA : A ≠ 0) :
    typeISecondNativeModuli d R H F α β ⊆ typeISecondInitialPNats (secondHWindowEnd (nativeModulusIndex d R₀)) ∧
      typeISecondNativeFrequencies A R H F α β ⊆
        DIPoisson.finiteFrequencies (secondHWindowEnd (nativeDeterminantIndex A R₀ H₀)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hH1 : (1 : ℝ) ≤ H₀ := by exact_mod_cast hH₀
  have hA1 : (1 : ℝ) ≤ A.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hA
  have hV1 : 1 ≤ 4 * ((d : ℝ) * R₀) ^ 2 := by
    nlinarith [one_le_mul_of_one_le_of_one_le hd1 hR1]
  have hW1 : 1 ≤ 4 * (A.natAbs : ℝ) * R₀ * H₀ := by
    have hh := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA1 hR1) hH1
    nlinarith
  exact native_completion_supports d R₀ H₀ R H hR hH F α β A _ _
    (secondHRoundHeight_bounds hV1).1 (secondHRoundHeight_bounds hW1).1

theorem nativeDeterminantScale_upper (A : ℤ) (R₀ H₀ : ℕ)
    (hcap : 1 ≤ 4 * (A.natAbs : ℝ) * R₀ * H₀) :
    secondHWindowScale (nativeDeterminantIndex A R₀ H₀) ≤
      2 * (4 * (A.natAbs : ℝ) * R₀ * H₀) := by
  have hh := (secondHRoundHeight_bounds hcap).2
  change (secondHWindowEnd (nativeDeterminantIndex A R₀ H₀) : ℝ) / 2 ≤ _
  change (secondHWindowEnd (nativeDeterminantIndex A R₀ H₀) : ℝ) ≤ _ at hh
  linarith

end

end Erdos287.ClassicalDI.TypeI.Gram
