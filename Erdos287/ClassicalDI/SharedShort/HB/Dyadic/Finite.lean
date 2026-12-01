import Erdos287.ClassicalDI.SharedShort.HB.Rows

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
  (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ) (C U T V : Finset ℕ)
  (alpha : ℕ → ℂ) (beta : ℕ → ℕ → ℂ)

/-- Partition the genuine short column while retaining every original root weight. -/
theorem actualWFRow_column_dyadic :
    actualWFRow A e N hN P f g C U T V alpha beta =
      ∑ b ∈ dyadicSlices V,
        actualWFRow A e N hN P f g C U T (dyadicSlice V b) alpha beta := by
  unfold actualWFRow actualPairCarrierUnitShortRow unitShortColumn
  simp_rw [sum_dyadicSlice_eq V, mul_sum]
  simp_rw [sum_comm (s := univ) (t := dyadicSlices V)]
  simp_rw [sum_comm (s := U) (t := dyadicSlices V)]
  exact sum_comm

/-- All three finite partitions of the original two-factor row. -/
theorem actualWFRow_three_dyadic :
    actualWFRow A e N hN P f g C U T V alpha beta =
      ∑ c ∈ dyadicSlices C, ∑ a ∈ dyadicSlices U, ∑ b ∈ dyadicSlices V,
        actualWFRow A e N hN P f g (dyadicSlice C c) (dyadicSlice U a) T
          (dyadicSlice V b) alpha beta := by
  rw [actualWFRow_factor_dyadic A e N hN P f g C U T V alpha beta]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro a ha
  exact actualWFRow_column_dyadic A e N hN P f g _ _ T V alpha beta

/-- Column coefficients only need equality on their actual finite carrier. -/
theorem actualWFRow_column_congr (beta' : ℕ → ℕ → ℂ)
    (hbeta : ∀ u ∈ U, ∀ v ∈ V, beta u v = beta' u v) :
    actualWFRow A e N hN P f g C U T V alpha beta =
      actualWFRow A e N hN P f g C U T V alpha beta' := by
  unfold actualWFRow actualPairCarrierUnitShortRow unitShortColumn
  apply sum_congr rfl
  intro s hs
  congr 1
  apply sum_congr rfl
  intro u hu
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  exact sum_congr rfl fun v hv => by rw [hbeta u hu v hv]

/-- Zero extension changes only the finite carrier, never the original coefficients. -/
theorem actualWFRow_column_extend (V' : Finset ℕ) (hVV : V ⊆ V')
    (hzero : ∀ u ∈ U, ∀ v ∈ V', v ∉ V → beta u v = 0) :
    actualWFRow A e N hN P f g C U T V alpha beta =
      actualWFRow A e N hN P f g C U T V' alpha beta := by
  unfold actualWFRow actualPairCarrierUnitShortRow unitShortColumn
  apply sum_congr rfl
  intro s hs
  congr 1
  apply sum_congr rfl
  intro u hu
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  exact sum_subset hVV fun v hv hn => by rw [hzero u hu v hv hn, zero_mul]

theorem actualWFRow_column_carrier_congr (V' : Finset ℕ)
    (hmem : ∀ u ∈ U, ∀ v, beta u v ≠ 0 → (v ∈ V ↔ v ∈ V')) :
    actualWFRow A e N hN P f g C U T V alpha beta =
      actualWFRow A e N hN P f g C U T V' alpha beta := by
  apply (actualWFRow_column_extend A e N hN P f g C U T V alpha beta (V ∪ V')
    subset_union_left ?_).trans
  · symm
    apply actualWFRow_column_extend A e N hN P f g C U T V' alpha beta (V ∪ V')
      subset_union_right
    intro u hu v hv hn
    by_contra hz
    exact hn ((hmem u hu v hz).mp ((mem_union.mp hv).resolve_right hn))
  · intro u hu v hv hn
    by_contra hz
    exact hn ((hmem u hu v hz).mpr ((mem_union.mp hv).resolve_left hn))

theorem dyadicSlice_subset_interval {D : Finset ℕ} (hD : ∀ d ∈ D, 0 < d) (b : ℕ) :
    dyadicSlice D b ⊆ Ico (2 ^ b) (2 ^ (b + 1)) := by
  intro d hd
  exact mem_Ico.mpr (dyadicSlice_positive_bounds _ hd (hD d (mem_filter.mp hd).1))

end
end Erdos287.ClassicalDI.SharedShort.HB
