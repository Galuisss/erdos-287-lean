import Erdos287.RootDistributionReduction.TypeIInterval
import Erdos287.RootDistributionReduction.FiniteAbel

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIResidueTest (q c v : ℕ) [NeZero q] (u : ℤ) : ℝ := by
  classical
  exact (if (u : ZMod q) * (v : ZMod q) = (c : ZMod q) then 1 else 0) -
    (q.totient : ℝ)⁻¹ * (if IsUnit ((u : ZMod q) * (v : ZMod q)) then 1 else 0)

theorem sum_nat_Ioc_eq_int_Ioc {K : Type*} [AddCommMonoid K] (F : ℤ → K) (L R : ℕ) :
    (∑ u ∈ Ioc L R, F (u : ℤ)) = ∑ u ∈ Ioc (L : ℤ) R, F u := by
  classical
  have he : Ioc (L : ℤ) (R : ℤ) = (Ioc L R).map Nat.castEmbedding := by
    ext z
    simp only [mem_Ioc, mem_map, Nat.castEmbedding_apply]
    constructor
    · intro hz
      lift z to ℕ using (by omega)
      exact ⟨z, by exact_mod_cast hz, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact_mod_cast hn
  rw [he, sum_map]
  rfl

theorem typeIResidueTest_prefix_bound (q c v : ℕ) [NeZero q] (hc : c.Coprime q)
    (L R : ℕ) (hLR : L ≤ R) :
    |∑ u ∈ Ioc L R, typeIResidueTest q c v (u : ℤ)| ≤ 2 := by
  rw [sum_nat_Ioc_eq_int_Ioc]
  exact typeIIntervalDiscrepancy_bound q c v hc L R (by exact_mod_cast hLR)

theorem log_weighted_prefix_bound (a : ℕ → ℝ) (L R : ℕ) (hL : 1 ≤ L) (hLR : L ≤ R)
    (hprefix : ∀ t, L ≤ t → t ≤ R → |∑ u ∈ Ioc L t, a u| ≤ 2) :
    |∑ u ∈ Ioc L R, a u * Real.log u| ≤ 4 * Real.log R := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast hL.trans hLR
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  rw [finite_partial_summation a (fun u ↦ Real.log u) L R hLR]
  apply (abs_add_le _ _).trans
  have hmain : |(∑ u ∈ Ioc L R, a u) * Real.log R| ≤ 2 * Real.log R := by
    rw [abs_mul, abs_of_nonneg hlogR]
    exact mul_le_mul_of_nonneg_right (hprefix R hLR le_rfl) hlogR
  have hrest : |∑ t ∈ Ico L R, (∑ u ∈ Ioc L t, a u) * (Real.log t - Real.log (t + 1 : ℕ))| ≤
      2 * (Real.log R - Real.log L) := by
    calc
      _ ≤ ∑ t ∈ Ico L R, 2 * (Real.log (t + 1 : ℕ) - Real.log t) := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro t ht
        have htL := (mem_Ico.mp ht).1
        have htR := (mem_Ico.mp ht).2.le
        have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
        have hlog := Real.log_le_log ht0 (show (t : ℝ) ≤ (t + 1 : ℕ) by exact_mod_cast Nat.le_succ t)
        rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlog)]
        exact mul_le_mul_of_nonneg_right (hprefix t htL htR) (sub_nonneg.mpr hlog)
      _ = _ := by rw [← mul_sum, sum_Ico_sub (fun t : ℕ ↦ Real.log t) hLR]
  linarith only [hmain, hrest, hlogL]

/-- The actual logarithmic long HB factor has the same uniform interval control. -/
theorem typeIResidueTest_log_bound (q c v : ℕ) [NeZero q] (hc : c.Coprime q)
    (L R : ℕ) (hL : 1 ≤ L) (hLR : L ≤ R) :
    |∑ u ∈ Ioc L R, typeIResidueTest q c v (u : ℤ) * Real.log u| ≤ 4 * Real.log R :=
  log_weighted_prefix_bound _ L R hL hLR (fun t ht htr ↦ typeIResidueTest_prefix_bound q c v hc L t ht)

end

end Erdos287.PairPrimeMoment
