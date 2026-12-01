import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaBlockActivity
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Ico

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIFirst_dyadicSlice_Ico (S : Finset ℕ) (hS : ∀ v ∈ S, 0 < v) (b : ℕ) :
    dyadicSlice S b ⊆ Ico (2 ^ b) (2 * 2 ^ b) := by
  simpa only [pow_succ, Nat.mul_comm] using typeIFirst_dyadic_slice_subset_Ico S hS b

theorem typeIFirst_dyadicSlice_real_bounds (S : Finset ℕ) (hS : ∀ v ∈ S, 0 < v)
    (b v : ℕ) (hv : v ∈ dyadicSlice S b) :
    (2 : ℝ) ^ b ≤ v ∧ (v : ℝ) ≤ 2 * (2 : ℝ) ^ b := by
  have hh := mem_Ico.mp (typeIFirst_dyadicSlice_Ico S hS b hv)
  constructor
  · exact_mod_cast hh.1
  · exact_mod_cast hh.2.le

theorem typeIFirst_dyadicSlice_ratio (S : Finset ℕ) (hS : ∀ v ∈ S, 0 < v)
    (b v : ℕ) (hv : v ∈ dyadicSlice S b) :
    (v : ℝ) / ((2 ^ b : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
  have hh := typeIFirst_dyadicSlice_real_bounds S hS b v hv
  have hp : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos b
  constructor
  · apply (le_div_iff₀ hp).mpr
    simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using hh.1
  · apply (div_le_iff₀ hp).mpr
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh.2

theorem typeIFirst_dyadicSlice_card (S : Finset ℕ) (hS : ∀ v ∈ S, 0 < v) (b : ℕ) :
    ((dyadicSlice S b).card : ℝ) ≤ (2 : ℝ) ^ b := by
  exact_mod_cast typeIFirst_Ico_card_le (dyadicSlice S b) (2 ^ b) (typeIFirst_dyadicSlice_Ico S hS b)

end

end Erdos287.PairPrimeMoment
