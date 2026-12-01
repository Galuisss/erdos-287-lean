import Erdos287.RootDistributionReduction.ModerateTypeI.HBJointSmoothing

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset Erdos287.PairPrimeMoment

theorem hbTypeI_pairs_eq_jointSharp (F : ℕ → ℂ) (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (X Y : ℕ) :
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧
      (∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.1 : ℂ) *
          (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
            F (p.1 * p.2)) =
        ∑ v ∈ Icc 1 (Y / 2 ^ box i),
          (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
            ∑ u ∈ Icc 1 Y, (if i.val = j + (j - 1) then (Real.log u : ℂ) else 1) *
              (typeIRealSharp (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) u *
                typeIRealSharp (hbWindowLower X block) (hbWindowUpper Y block) ((u : ℝ) * v) : ℝ) *
              F (u * v) := by
  classical
  obtain ⟨i, hsel, hi, hσ⟩ := hb_typeI_outer_selection box hI
  refine ⟨i, hi, hsel, ?_⟩
  have he (u : ℕ) (hu : 0 < u) :
      (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u : ℂ) =
        if u ∈ Ico (2 ^ box i) (2 ^ (box i + 1)) then
          (if i.val = j + (j - 1) then (Real.log u : ℂ) else 1) else 0 := by
    rw [hsel, hb_singleton_left_factor, hb_typeI_factor_apply hj i hi (box i) u hu]
    by_cases hm : u ∈ Ico (2 ^ box i) (2 ^ (box i + 1)) <;>
      by_cases hl : i.val = j + (j - 1) <;>
        simp only [hm, hl, ite_true, ite_false, Complex.ofReal_one, Complex.ofReal_zero]
  calc
    _ = ∑ p ∈ productPairDomain (dyadicSlice (Ioc X Y) block),
        (if p.1 ∈ Ico (2 ^ box i) (2 ^ (box i + 1)) then
          (if i.val = j + (j - 1) then (Real.log p.1 : ℂ) else 1) else 0) *
        (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
          F (p.1 * p.2) := by
      apply sum_congr rfl
      intro p hp
      exact congrArg (fun z : ℂ => z *
        (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) p.2 : ℂ) *
          F (p.1 * p.2)) (he p.1 (mem_productPairDomain.mp hp).1)
    _ = ∑ v ∈ Icc 1 (Y / 2 ^ box i),
        (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
          ∑ u ∈ Icc 1 Y, (if i.val = j + (j - 1) then (Real.log u : ℂ) else 1) *
            (if typeILongLower X block (box i) v < u ∧ u ≤ typeILongUpper Y block (box i) v then
              (1 : ℂ) else 0) * F (u * v) :=
      dyadic_product_pairs_eq_longSharp F
        (fun u => if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
        (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
        X Y block (box i)
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      congr 1
      apply sum_congr rfl
      intro u hu
      rw [typeI_joint_sharp_nat_eq X Y block (box i) u v (mem_Icc.mp hv).1 (mem_Icc.mp hu).2]
      by_cases hlong : typeILongLower X block (box i) v < u ∧ u ≤ typeILongUpper Y block (box i) v <;>
        simp only [hlong, and_self, ite_true, ite_false, Complex.ofReal_one, Complex.ofReal_zero]

end
end Erdos287.ClassicalDI.TypeI
