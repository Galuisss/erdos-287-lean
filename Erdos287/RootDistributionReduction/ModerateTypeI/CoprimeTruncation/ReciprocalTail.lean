import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.HBCount
import Erdos287.RootDistributionReduction.UnitRootLabelMoments.RatioFibres
import Erdos287.RootDistributionReduction.UnitRootLabelMoments.Harmonic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem positive_multiples_reciprocal_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R d : ℕ) (hR : (R : ℝ) ≤ N ^ (3 : ℕ)) (hd : 0 < d) :
    (∑ r ∈ Icc 1 R with d ∣ r, (r : ℝ)⁻¹) ≤ N ^ (1 / (10 : ℝ) ^ 18) / d := by
  have ht : (∑ t ∈ Icc 1 (R / d), (t : ℝ)⁻¹) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply positive_label_reciprocal_sum_M26 hN
    intro t ht
    refine ⟨(mem_Icc.mp ht).1, ?_⟩
    exact (show (t : ℝ) ≤ R by exact_mod_cast ((mem_Icc.mp ht).2.trans (Nat.div_le_self _ _))).trans hR
  have hh := divisor_harmonic_multiples_le 0 R d hd
  simp only [pow_zero, one_div] at hh
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ (d : ℝ)⁻¹ by positivity)
  apply hh.trans
  simpa only [div_eq_mul_inv, mul_comm] using hm

theorem commonDivisor_reciprocal_tail_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R S K D : ℕ) (hR : (R : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ)) (hK : 0 < K) :
    (∑ d ∈ Ioc K D, ∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S,
      if d ∣ r ∧ d ∣ s then (r : ℝ)⁻¹ * (s : ℝ)⁻¹ else 0) ≤
      N ^ (2 / (10 : ℝ) ^ 18) / K := by
  have hN0 := pos_of_M26_quarter_le hN
  have hsquare : (∑ d ∈ Ioc K D, ((d : ℝ) ^ 2)⁻¹) ≤ (K : ℝ)⁻¹ := by
    by_cases hKD : K ≤ D
    · exact (sum_Ioc_inv_sq_le_sub hK.ne' hKD).trans (sub_le_self _ (by positivity))
    · have he : Ioc K D = ∅ := Ioc_eq_empty_of_le (by omega)
      simp only [he, sum_empty]
      positivity
  have hp (d : ℕ) (hd : d ∈ Ioc K D) :
      (∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S,
        if d ∣ r ∧ d ∣ s then (r : ℝ)⁻¹ * (s : ℝ)⁻¹ else 0) ≤
          N ^ (2 / (10 : ℝ) ^ 18) * ((d : ℝ) ^ 2)⁻¹ := by
    have hd0 := hK.trans (mem_Ioc.mp hd).1
    have he : (∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S,
        if d ∣ r ∧ d ∣ s then (r : ℝ)⁻¹ * (s : ℝ)⁻¹ else 0) =
        (∑ r ∈ Icc 1 R with d ∣ r, (r : ℝ)⁻¹) * (∑ s ∈ Icc 1 S with d ∣ s, (s : ℝ)⁻¹) := by
      rw [sum_filter, sum_filter, sum_mul_sum]
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro s hs
      by_cases hdr : d ∣ r <;> by_cases hds : d ∣ s <;> simp [hdr, hds]
    rw [he]
    calc
      _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) / d) * (N ^ (1 / (10 : ℝ) ^ 18) / d) :=
        mul_le_mul (positive_multiples_reciprocal_M26 hN R d hR hd0)
          (positive_multiples_reciprocal_M26 hN S d hS hd0) (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = _ := by rw [div_mul_div_comm, ← Real.rpow_add hN0]; norm_num [pow_two, div_eq_mul_inv]
  calc
    _ ≤ ∑ d ∈ Ioc K D, N ^ (2 / (10 : ℝ) ^ 18) * ((d : ℝ) ^ 2)⁻¹ := sum_le_sum hp
    _ = N ^ (2 / (10 : ℝ) ^ 18) * ∑ d ∈ Ioc K D, ((d : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ = _ := (div_eq_mul_inv _ _).symm

end

end Erdos287.PairPrimeMoment
