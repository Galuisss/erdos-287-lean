import Erdos287.RootDistributionReduction.TypeIRowBound

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def activeTypeIShorts (V : Finset ℕ) (F : ℕ → ℝ) (L R X Y : ℕ) : Finset ℕ := by
  classical
  exact V.filter fun v ↦ ∃ u ∈ Ioc L R, u * v ∈ Ioc X Y ∧ F u ≠ 0

theorem hbTypeIRootRow_active_short {ι : Type*} (S : Finset ι) (C : ι → ℂ) (q : ℕ) [NeZero q]
    (c : ι → ℕ) (V : Finset ℕ) (β : ℕ → ℂ) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) :
    hbTypeIRootRow S C q c V β σ block j box L R X Y =
      hbTypeIRootRow S C q c
        (activeTypeIShorts V (hbBoxLeft (dyadicHBCutoff block) j box
          (hbBoxOuterSelection σ block j box)) L R X Y) β σ block j box L R X Y := by
  classical
  unfold hbTypeIRootRow
  apply sum_congr rfl
  intro a ha
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro v hv hinactive
  have hn : ¬∃ u ∈ Ioc L R, u * v ∈ Ioc X Y ∧
      hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u ≠ 0 := by
    intro hh
    exact hinactive (mem_filter.mpr ⟨hv, hh⟩)
  have hz : (∑ u ∈ Ioc L R, if u * v ∈ Ioc X Y then
      hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u *
        typeIResidueTest q (c a) v (u : ℤ) else 0) = 0 := by
    apply sum_eq_zero
    intro u hu
    by_cases hp : u * v ∈ Ioc X Y
    · have hf : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u = 0 := by
        by_contra hf
        exact hn ⟨u, hu, hp, hf⟩
      rw [ite_eq_left hp, hf, zero_mul]
    · exact ite_eq_right hp
  rw [hz, Complex.ofReal_zero, mul_zero]

def hbBoxVeryLong (N σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) : Prop :=
  ∃ i, hbBoxOuterSelection σ block j box = {i} ∧ j ≤ i.val ∧
    N ^ (3 / 5 : ℝ) ≤ (2 : ℝ) ^ box i

theorem hbBoxVeryLong_support {N σ : ℝ} {block j : ℕ}
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (h : hbBoxVeryLong N σ block j box) {u : ℕ}
    (hu : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u ≠ 0) :
    N ^ (3 / 5 : ℝ) ≤ u := by
  obtain ⟨i, hi, hij, hsize⟩ := h
  rw [hi, hb_singleton_left_factor] at hu
  have hs := (dyadicArithmeticFactor_nezero_bounds _ (box i) u hu).1
  exact hsize.trans (by exact_mod_cast hs)

theorem activeTypeIShorts_veryLong_bounds {N : ℝ} (hN0 : 0 < N) (hN1 : 1 ≤ N)
    (V : Finset ℕ) (F : ℕ → ℝ) (L R X Y : ℕ) (hV : ∀ v ∈ V, 0 < v)
    (hF : ∀ u, F u ≠ 0 → N ^ (3 / 5 : ℝ) ≤ u)
    (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ∀ v ∈ activeTypeIShorts V F L R X Y, 0 < v ∧ (v : ℝ) ≤ N ^ (41 / 100 : ℝ) := by
  classical
  intro v hv
  have hh := mem_filter.mp hv
  obtain ⟨u, hu, hp, hfu⟩ := hh.2
  refine ⟨hV v hh.1, ?_⟩
  have hprod : (u : ℝ) * (v : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (u : ℝ) * (v : ℝ) ≤ Y by exact_mod_cast (mem_Ioc.mp hp).2).trans hY
  have hlong := hF u hfu
  have hm := mul_le_mul_of_nonneg_right hlong (show (0 : ℝ) ≤ v from Nat.cast_nonneg v)
  have hdiv : (v : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) / N ^ (3 / 5 : ℝ) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hN0 _)).mpr
    nlinarith only [hm, hprod]
  apply hdiv.trans
  rw [← Real.rpow_sub hN0]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

end

end Erdos287.PairPrimeMoment
