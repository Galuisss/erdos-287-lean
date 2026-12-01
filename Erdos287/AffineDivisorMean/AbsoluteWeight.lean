import Erdos287.AffineDivisorMean.DispersionMean

/-! The literal absolute-value divisor weight in B5. -/

namespace Erdos287.AffineDivisorMean

open scoped Classical

noncomputable def dispersionAbsColumnWeight {ι : Type*} (J : Finset ι)
    (A : ι → ℕ) (B : ι → ℤ) (u s : ℕ) (a : ℤ) (n : ℕ) : ℝ :=
  (n.divisors.card : ℝ) * (((((u : ℤ) * n - a) / s).natAbs).divisors.card : ℝ) *
    ∏ j ∈ J, (((((A j : ℤ) * u * n + B j).natAbs).divisors.card : ℝ))

theorem dispersionColumnWeight_eq_abs {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (u s : ℕ) (a : ℤ) (n : ℕ)
    (hpositive : ∀ j ∈ dispersionFactorSet J, 0 ≤ dispersionValue A B u s a n j) :
    dispersionColumnWeight J A B u s a n = dispersionAbsColumnWeight J A B u s a n := by
  unfold dispersionColumnWeight
  calc
    _ = ∏ j ∈ dispersionFactorSet J, ((dispersionValue A B u s a n j).natAbs.divisors.card : ℝ) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hh : (dispersionValue A B u s a n j).toNat = (dispersionValue A B u s a n j).natAbs := by
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg (hpositive j hj), Int.natAbs_of_nonneg (hpositive j hj)]
      rw [hh]
    _ = _ := by
      rw [dispersionFactorSet, Finset.prod_disjSum]
      norm_num [Fin.prod_univ_two, dispersionValue, dispersionAbsColumnWeight]

end Erdos287.AffineDivisorMean
