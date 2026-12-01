import Erdos287.ClassicalDI.SharedShort.WFRow
import Erdos287.RootDistributionReduction.ModerateTypeI.AdaptiveGrouping

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
  (P : Finset (ℕ × ℕ)) (f g : ArithmeticFunction ℂ) (S U T V : Finset ℕ)
  (alpha : ℕ → ℂ) (beta : ℕ → ℕ → ℂ)

theorem actualWFRow_short_dyadic :
    actualWFRow A e N hN P f g S U T V alpha beta =
      ∑ c ∈ dyadicSlices S, actualWFRow A e N hN P f g (dyadicSlice S c) U T V alpha beta := by
  unfold actualWFRow
  exact sum_dyadicSlice_eq S _

theorem actualWFRow_long_dyadic :
    actualWFRow A e N hN P f g S U T V alpha beta =
      ∑ a ∈ dyadicSlices U, actualWFRow A e N hN P f g S (dyadicSlice U a) T V alpha beta := by
  unfold actualWFRow
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [← mul_sum]
  congr 1
  exact sum_dyadicSlice_eq U _

theorem actualWFRow_factor_dyadic :
    actualWFRow A e N hN P f g S U T V alpha beta =
      ∑ c ∈ dyadicSlices S, ∑ a ∈ dyadicSlices U,
        actualWFRow A e N hN P f g (dyadicSlice S c) (dyadicSlice U a) T V alpha beta := by
  rw [actualWFRow_short_dyadic A e N hN P f g S U T V alpha beta]
  apply sum_congr rfl
  intro c hc
  exact actualWFRow_long_dyadic A e N hN P f g (dyadicSlice S c) U T V alpha beta

/-- First Cauchy on the genuine dyadic long factor, with the original zero/nonzero cutoff. -/
theorem actualWFRow_dyadic_window_cauchy
    (r Y a : ℕ) (w L R : ℝ) (hY : 5 * (2 : ℝ) ^ a ≤ (Y : ℝ))
    (beta₀ : ℕ → ℂ) :
    ‖actualWFRow A e N hN P f g S (Ico (2 ^ a) (2 ^ (a + 1))) T V alpha
      (fun u => smoothProductWindowCoefficient r w L R u beta₀)‖ ^ 2 ≤
      (∑ s ∈ S, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
        (∑ u ∈ Ico (2 ^ a) (2 ^ (a + 1)), ‖alpha u‖ ^ 2) *
          ∑ s ∈ S, (actualPairCarrierUnitCutoff (A := A) (e := e)
            (S := P.image Prod.snd) (T := T) (short := s) P hN (coprimeWFFactor f s)
              DICutoff.order r Y ((2 : ℝ) ^ a) w L R V beta₀).re := by
  apply actualWFRow_window_cauchy A e N hN P f g S _ T V alpha beta₀ r Y (by positivity) hY w L R
  intro u hu
  have ha : 0 < (2 : ℝ) ^ a := by positivity
  constructor
  · apply (le_div_iff₀ ha).mpr
    simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le.mpr (mem_Ico.mp hu).1 : ((2 ^ a : ℕ) : ℝ) ≤ u)
  · apply (div_le_iff₀ ha).mpr
    have hlt : (u : ℝ) < (2 : ℝ) ^ (a + 1) := by exact_mod_cast (mem_Ico.mp hu).2
    rw [pow_succ] at hlt
    nlinarith only [hlt, ha]

end
end Erdos287.ClassicalDI.SharedShort
