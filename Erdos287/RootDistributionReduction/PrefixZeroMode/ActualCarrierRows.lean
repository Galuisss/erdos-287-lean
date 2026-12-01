import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualCarrierZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualPairCarrierUnitShortRow (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ r ∈ T, ∑ aux ∈ S, if (r * short, aux) ∈ P then
    actualUnitLabelShortRow A e N hN f short aux r V β u else 0

theorem actualPairCarrierUnitShortRow_eq_densityRoots (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short) P hN f V β u =
      ∑ i : ActualDensityRoot A e N S T short,
        actualPairCarrierRootWeight P hN f i * unitShortColumn V β (actualDensityModulus i) (actualDensityResidue i) u := by
  let F : ℕ × ℕ → ℂ := fun p ↦ if (p.2 * short, p.1) ∈ P then
    actualUnitLabelShortRow A e N hN f short p.1 p.2 V β u else 0
  calc
    _ = ∑ p ∈ S ×ˢ T, F p := by
      unfold actualPairCarrierUnitShortRow
      rw [sum_comm]
      exact (sum_product S T F).symm
    _ = ∑ p ∈ actualDensityLabels A e N S T short, F p := by
      unfold actualDensityLabels
      rw [sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hg : actualPoissonLabelGood A e N short p.1 p.2
      · rw [ite_eq_left hg]
      · rw [ite_eq_right hg]
        dsimp only [F]
        split_ifs
        · unfold actualUnitLabelShortRow
          rw [dite_eq_right hg]
        · rfl
    _ = ∑ d : ActualDensityLabel A e N S T short, F d.val := finset_sum_eq_subtype_sum _ _
    _ = ∑ d : ActualDensityLabel A e N S T short,
        ∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1},
          actualPairCarrierRootWeight P hN f ⟨d, a⟩ *
            unitShortColumn V β (actualDensityModulus ⟨d, a⟩) (actualDensityResidue ⟨d, a⟩) u := by
      apply sum_congr rfl
      intro d hd
      by_cases hdP : (d.val.2 * short, d.val.1) ∈ P
      · dsimp only [F]
        rw [if_pos hdP, actualDensityLabel_row hN f d V β u]
        apply sum_congr rfl
        intro a ha
        rw [actualPairCarrierRootWeight, if_pos hdP]
      · dsimp only [F]
        rw [if_neg hdP]
        symm
        apply sum_eq_zero
        intro a ha
        rw [actualPairCarrierRootWeight, if_neg hdP, zero_mul]
    _ = _ := by rw [Fintype.sum_sigma]

def actualPairCarrierUnitCutoff (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 0 Y, (DICutoff.phi rPhi ((u : ℝ) / M) : ℂ) *
    (actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f V (smoothProductWindowCoefficient r w L R u β) u *
      star (actualPairCarrierUnitShortRow (A := A) (e := e) (S := S) (T := T) (short := short)
        P hN f V (smoothProductWindowCoefficient r w L R u β) u))

theorem actualPairCarrierUnitCutoff_eq_pairs (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r Y : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualPairCarrierUnitCutoff (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r Y M w L R V β =
      ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
        actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
          productWindowUnitPairCount rPhi r Y M w L R w L R
            (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z) V V β β := by
  unfold actualPairCarrierUnitCutoff
  simp_rw [actualPairCarrierUnitShortRow_eq_densityRoots P hN f]
  rw [finite_complex_row_square]
  rfl

end

end Erdos287.PairPrimeMoment
