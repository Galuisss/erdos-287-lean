import Erdos287.RootDistributionReduction.PrimePowers
import Mathlib.Algebra.BigOperators.Intervals

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem finite_partial_summation {K : Type*} [CommRing K] (a b : ℕ → K) (L R : ℕ) (hLR : L ≤ R) :
    (∑ m ∈ Finset.Ioc L R, a m * b m) =
      (∑ m ∈ Finset.Ioc L R, a m) * b R +
        ∑ t ∈ Finset.Ico L R, (∑ m ∈ Finset.Ioc L t, a m) * (b t - b (t + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLR
  induction d with
  | zero => simp only [Nat.add_zero, Finset.Ioc_self, Finset.Ico_self, Finset.sum_empty, zero_mul, add_zero]
  | succ d ih =>
    change (∑ m ∈ Finset.Ioc L (L + d + 1), a m * b m) =
      (∑ m ∈ Finset.Ioc L (L + d + 1), a m) * b (L + d + 1) +
        ∑ t ∈ Finset.Ico L (L + d + 1), (∑ m ∈ Finset.Ioc L t, a m) * (b t - b (t + 1))
    rw [Finset.sum_Ioc_succ_top (show L ≤ L + d by omega) (fun m ↦ a m * b m),
      Finset.sum_Ioc_succ_top (show L ≤ L + d by omega) a,
      Finset.sum_Ico_succ_top (show L ≤ L + d by omega), ih (by omega)]
    ring

theorem finite_mangoldt_partial_summation (w : ℕ → ℂ) (L R : ℕ) (hLR : L ≤ R) :
    (∑ m ∈ Finset.Ioc L R, (ArithmeticFunction.vonMangoldt m : ℂ) * w m / (Real.log m : ℂ)) =
      (∑ m ∈ Finset.Ioc L R, (ArithmeticFunction.vonMangoldt m : ℂ) * w m) / (Real.log R : ℂ) +
        ∑ t ∈ Finset.Ico L R,
          (∑ m ∈ Finset.Ioc L t, (ArithmeticFunction.vonMangoldt m : ℂ) * w m) *
            ((Real.log t : ℂ)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ) : ℂ)⁻¹) := by
  simpa only [div_eq_mul_inv] using finite_partial_summation
    (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ) * w m) (fun m ↦ (Real.log m : ℂ)⁻¹) L R hLR

end

end Erdos287.PairPrimeMoment
