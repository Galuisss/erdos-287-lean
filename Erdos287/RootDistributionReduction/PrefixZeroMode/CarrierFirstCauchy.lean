import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierPoisson
import Erdos287.RootDistributionReduction.SmoothColumnExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

theorem finite_column_cauchy {ι : Type*} (U : Finset ι) (α Z : ι → ℂ) :
    ‖∑ u ∈ U, α u * Z u‖ ^ (2 : ℕ) ≤
      (∑ u ∈ U, ‖α u‖ ^ (2 : ℕ)) * ∑ u ∈ U, ‖Z u‖ ^ (2 : ℕ) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U (fun u ↦ α u * Z u)) 2
  simp only [norm_mul] at hh
  exact hh.trans (sum_mul_sq_le_sq_mul_sq U (fun u ↦ ‖α u‖) (fun u ↦ ‖Z u‖))

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualPairCarrierUnitCutoff_re (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    (actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r Y M w L R V β).re =
      ∑ u ∈ Icc 0 Y, DICutoff.phi rPhi ((u : ℝ) / M) *
        ‖actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short)
          P hN f V (smoothProductWindowCoefficient r w L R u β) u‖ ^ (2 : ℕ) := by
  unfold actualPairCarrierUnitCutoff
  simp only [← complex_norm_sq, ← Complex.ofReal_mul, ← complex_finset_sum, Complex.ofReal_re]

theorem actualPairCarrierUnitRow_first_cauchy (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (r Y : ℕ) {M : ℝ} (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ)) (w L R : ℝ)
    (V U : Finset ℕ) (β α : ℕ → ℂ)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4) :
    ‖∑ u ∈ U, α u * actualPairCarrierUnitShortRow
      (A := A) (e := e) (S := S) (T := T) (short := short)
        P hN f V (smoothProductWindowCoefficient r w L R u β) u‖ ^ (2 : ℕ) ≤
      (∑ u ∈ U, ‖α u‖ ^ (2 : ℕ)) *
        (actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
          P hN f DICutoff.order r Y M w L R V β).re := by
  have hsub : U ⊆ Icc 0 Y := by
    intro u hu
    have huM := (div_le_iff₀ hM).mp (hU u hu).2
    exact mem_Icc.mpr ⟨Nat.zero_le _, by exact_mod_cast (show (u : ℝ) ≤ Y by linarith only [huM, hY, hM])⟩
  apply (finite_column_cauchy U α _).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [actualPairCarrierUnitCutoff_re]
  calc
    _ = ∑ u ∈ U, DICutoff.phi DICutoff.order ((u : ℝ) / M) *
        ‖actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short)
          P hN f V (smoothProductWindowCoefficient r w L R u β) u‖ ^ (2 : ℕ) := by
      apply sum_congr rfl
      intro u hu
      rw [DICutoff.phi_eq_one (hU u hu), one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun u hu _ ↦ mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))

end

end Erdos287.PairPrimeMoment
