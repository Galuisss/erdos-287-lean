import Erdos287.RootDistributionReduction.TypeIPlainRowBound
import Erdos287.RootDistributionReduction.HBMovingWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem productPairDomain_eq_positive_rows (S : Finset ℕ) (Y : ℕ)
    (hS : ∀ m ∈ S, 0 < m ∧ m ≤ Y) (f g : ℕ → ℂ) (T : ℕ → ℕ → ℂ) (hf : f 1 = 0) :
    (∑ p ∈ productPairDomain S, f p.1 * g p.2 * T p.1 p.2) =
      ∑ v ∈ Icc 1 Y, g v * ∑ u ∈ Ioc 1 Y, if u * v ∈ S then f u * T u v else 0 := by
  classical
  rw [productPairDomain_eq_rectangle (fun m hm ↦ (hS m hm).1) (fun m hm ↦ (hS m hm).2),
    sum_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro v hv
  calc
    _ = g v * ∑ u ∈ Icc 1 Y, if u * v ∈ S then f u * T u v else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u hu
      split_ifs <;> ring
    _ = _ := by
      congr 1
      symm
      apply sum_subset (fun u hu ↦ mem_Icc.mpr ⟨by have hh := (mem_Ioc.mp hu).1; omega, (mem_Ioc.mp hu).2⟩)
      intro u hu hnot
      have hu1 : u = 1 := by
        have hh := mem_Icc.mp hu
        have hn : ¬(1 < u ∧ u ≤ Y) := by simpa only [mem_Ioc] using hnot
        omega
      subst u
      split_ifs <;> simp only [hf, zero_mul]

def hbUnitCenteredRootBox {ι : Type*} (S : Finset ι) (C : ι → ℂ) (q : ℕ) [NeZero q]
    (c : ι → ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) : ℂ :=
  ∑ a ∈ S, C a * ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
    (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
      (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
        (typeIResidueTest q (c a) p.2 (p.1 : ℤ) : ℂ)

/-- The full actual HB box becomes precisely the Type I finite row,
including the original outer dyadic product block. -/
theorem hbUnitCenteredRootBox_eq_row {ι : Type*} (S : Finset ι) (C : ι → ℂ) (q : ℕ) [NeZero q]
    (c : ι → ℕ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (hzero : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0) :
    hbUnitCenteredRootBox S C q c σ block j box X Y =
      hbTypeIRootRow S C q c (Icc 1 Y)
        (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          σ block j box 1 Y (hbWindowLower X block) (hbWindowUpper Y block) := by
  classical
  unfold hbUnitCenteredRootBox hbTypeIRootRow
  apply sum_congr rfl
  intro a ha
  congr 1
  rw [productPairDomain_eq_positive_rows (dyadicSlice (Ioc X Y) block) Y
    (fun m hm ↦ ⟨by have hh := (mem_Ioc.mp (mem_filter.mp hm).1).1; omega,
      (mem_Ioc.mp (mem_filter.mp hm).1).2⟩)
    (fun u ↦ (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ))
    (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
    (fun u v ↦ (typeIResidueTest q (c a) v (u : ℤ) : ℂ)) (by rw [hzero, Complex.ofReal_zero])]
  apply sum_congr rfl
  intro v hv
  congr 1
  rw [complex_finset_sum]
  apply sum_congr rfl
  intro u hu
  simp only [mem_hbWindow_iff, mem_Ioc]
  split_ifs <;> simp only [Complex.ofReal_mul, Complex.ofReal_zero]

attribute [local irreducible] sieveDimension M26

theorem hbBoxVeryLong_at_one_zero {N σ : ℝ} (hN : 1 < N) {block j : ℕ}
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hVeryLong : hbBoxVeryLong N σ block j box) :
    hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) 1 = 0 := by
  by_contra hn
  have hh := hbBoxVeryLong_support box hVeryLong hn
  have hp : 1 < N ^ (3 / 5 : ℝ) := Real.one_lt_rpow hN (by norm_num)
  norm_num at hh
  linarith only [hh, hp]

end

end Erdos287.PairPrimeMoment
