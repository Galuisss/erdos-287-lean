import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight
import Erdos287.TypeIIDeletions.CrossClassCount
import Mathlib.Analysis.PSeries

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def affineSquareDivisorClass (Y B : ℕ) (A : ℤ) (d : ℕ) : Finset ℕ :=
  (Icc 1 Y).filter (fun m ↦ ((d ^ 2 : ℕ) : ℤ) ∣ (B : ℤ) * m - A)

def affineSquareDivisorTail (Y B : ℕ) (A : ℤ) (K D : ℕ) : Finset ℕ :=
  ((Ioc K D).filter (fun d ↦ B.Coprime d)).biUnion (affineSquareDivisorClass Y B A)

theorem affineSquareDivisorClass_card (Y B : ℕ) (A : ℤ) (d : ℕ) (hB : B.Coprime d) :
    ((affineSquareDivisorClass Y B A d).card : ℝ) ≤ (Y : ℝ) / (d : ℝ) ^ 2 + 1 := by
  have hunit := (ZMod.isUnit_iff_coprime B (d ^ 2)).mpr (hB.pow_right 2)
  have hclass (m : ℕ) (hm : m ∈ affineSquareDivisorClass Y B A d) :
      (B : ZMod (d ^ 2)) * (m : ZMod (d ^ 2)) = (A : ZMod (d ^ 2)) := by
    apply sub_eq_zero.mp
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((B : ℤ) * m - A) (d ^ 2)).mpr (mem_filter.mp hm).2
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hh
  have hc := TypeIIDeletions.interval_modEq_card (affineSquareDivisorClass Y B A d) Y (d ^ 2)
    (filter_subset _ _) (by
      intro m hm n hn
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hunit.mul_left_cancel ((hclass m hm).trans (hclass n hn).symm)))
  simpa only [Nat.cast_pow] using hc

theorem affineSquareDivisorTail_card (Y B : ℕ) (A : ℤ) (K D : ℕ) (hK : 0 < K) :
    ((affineSquareDivisorTail Y B A K D).card : ℝ) ≤ (Y : ℝ) / K + D := by
  classical
  have hs : (∑ d ∈ Ioc K D, ((d : ℝ) ^ 2)⁻¹) ≤ (K : ℝ)⁻¹ := by
    by_cases hKD : K ≤ D
    · exact (sum_Ioc_inv_sq_le_sub hK.ne' hKD).trans (sub_le_self _ (by positivity))
    · have he : Ioc K D = ∅ := Ioc_eq_empty_of_le (by omega)
      simp only [he, sum_empty]
      positivity
  calc
    _ ≤ ∑ d ∈ (Ioc K D).filter (fun d ↦ B.Coprime d), ((affineSquareDivisorClass Y B A d).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ d ∈ (Ioc K D).filter (fun d ↦ B.Coprime d), ((Y : ℝ) / (d : ℝ) ^ 2 + 1) :=
      sum_le_sum fun d hd ↦ affineSquareDivisorClass_card Y B A d (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ Ioc K D, ((Y : ℝ) / (d : ℝ) ^ 2 + 1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = (Y : ℝ) * (∑ d ∈ Ioc K D, ((d : ℝ) ^ 2)⁻¹) + (D - K : ℕ) := by
      simp only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    _ ≤ (Y : ℝ) * (K : ℝ)⁻¹ + D :=
      add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) (by exact_mod_cast Nat.sub_le D K)
    _ = _ := by rw [div_eq_mul_inv]

end

end Erdos287.PairPrimeMoment
