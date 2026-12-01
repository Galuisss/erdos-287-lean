import Erdos287.RootDistributionReduction.ModerateTypeI.Factorization
import Erdos287.RootDistributionReduction.ActualUnitRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients FactorableUpper

theorem hbUnitCenteredRootBox_eq_positive_outer_rows {ι : Type*} (S : Finset ι)
    (C : ι → ℂ) (q : ℕ) [NeZero q] (c : ι → ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    hbUnitCenteredRootBox S C q c σ block j box X Y =
      ∑ u ∈ Icc 1 Y,
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) *
          unitRootShortRow S C q c (Icc 1 Y)
            (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
              (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
              else 0) u := by
  classical
  have hrectangle := productPairDomain_eq_rectangle
    (s := dyadicSlice (Ioc X Y) block) (B := Y)
    (fun m hm ↦ by have hh := (mem_Ioc.mp (mem_filter.mp hm).1).1; omega)
    (fun m hm ↦ (mem_Ioc.mp (mem_filter.mp hm).1).2)
  unfold hbUnitCenteredRootBox unitRootShortRow unitShortColumn
  rw [hrectangle]
  simp only [sum_filter, sum_product, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro v hv
  split_ifs <;> ring

attribute [local irreducible] sieveDimension M26

theorem unitHBRootKernel_mul_eq_sharp_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (short aux r : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    squarefreeArithmeticFactor f r * unitHBRootKernel A e N hN (r * short) aux σ block j box X Y =
      ∑ u ∈ Icc 1 Y,
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) *
          actualUnitLabelShortRow A e N hN f short aux r (Icc 1 Y)
            (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
              (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
              else 0) u := by
  classical
  by_cases h : actualPoissonLabelGood A e N short aux r
  · have h' : actualPoissonLabelGood A e N 1 aux (r * short) := by
      simpa only [actualPoissonLabelGood, mul_one] using h
    unfold unitHBRootKernel actualUnitLabelShortRow
    simp only [dite_eq_left h', dite_eq_left h]
    with_reducible
      simp only [mul_one]
    rw [hbUnitCenteredRootBox_eq_positive_outer_rows, mul_sum]
    apply sum_congr rfl
    intro u hu
    simp only [unitRootShortRow, retainedRootWFWeight, mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  · have h' : ¬actualPoissonLabelGood A e N 1 aux (r * short) := by
      simpa only [actualPoissonLabelGood, mul_one] using h
    unfold unitHBRootKernel actualUnitLabelShortRow
    simp only [dite_eq_right h', dite_eq_right h, mul_zero, sum_const_zero]

theorem unitHBKernel_mul_eq_sharp_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (T : Finset ℕ) (short : ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    (∑ r ∈ T, squarefreeArithmeticFactor f r *
      unitHBKernel A e N hN σ block j box X Y (r * short)) =
      ∑ u ∈ Icc 1 Y,
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) *
          actualUnitShortRow A e N hN f T (Icc 1 Y)
            (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
              (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
              else 0) short u := by
  unfold unitHBKernel actualUnitShortRow
  simp only [mul_sum]
  simp_rw [unitHBRootKernel_mul_eq_sharp_rows]
  rw [sum_rotate_three]

theorem gammaTypeICarrier_filter_squarefree (N : ℝ) :
    (gammaTypeICarrier N).filter Squarefree = gammaTypeICarrier N := by
  classical
  ext q
  simp only [gammaTypeICarrier, mem_filter]
  tauto

/-- Exact outer-WF expansion into the existing primitive centered row. -/
theorem gammaTypeI_convolution_eq_actualUnitShortRow {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (U V : ℝ) (hf : ∀ r, f r ≠ 0 → (r : ℝ) ≤ U)
    (hg : ∀ short, g short ≠ 0 → (short : ℝ) ≤ V) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    weightedRemainder (gammaTypeICarrier N) (unitHBKernel A e N hN σ block j box X Y) (f * g) =
      ∑ short ∈ Icc 1 ⌊V⌋₊, squarefreeArithmeticFactor g short *
        ∑ u ∈ Icc 1 Y,
          (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) *
            actualUnitShortRow A e N hN (rootShortFactor (gammaTypeICarrier N) f short)
              (Icc 1 ⌊U⌋₊) (Icc 1 Y)
              (fun v ↦ if u * v ∈ dyadicSlice (Ioc X Y) block then
                (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
                else 0) short u := by
  rw [← gammaTypeICarrier_filter_squarefree N,
    weightedRemainder_squarefree_convolution_bounded _ _ f g U V hf hg,
    gammaTypeICarrier_filter_squarefree]
  apply sum_congr rfl
  intro short hshort
  rw [unitHBKernel_mul_eq_sharp_rows]

end

end Erdos287.PairPrimeMoment
