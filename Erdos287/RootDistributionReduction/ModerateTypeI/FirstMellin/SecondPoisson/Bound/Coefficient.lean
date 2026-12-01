import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Gamma
import Erdos287.DIMellin.Columns
import Erdos287.DIMellin.Budget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeISecondDIFrequency (negative : Bool) (m : ℕ) : ℤ :=
  if negative then -(m : ℤ) else m

theorem typeISecondDIFrequency_ne_zero (negative : Bool) {m : ℕ} (hm : 0 < m) :
    typeISecondDIFrequency negative m ≠ 0 := by
  cases negative <;> simp only [typeISecondDIFrequency, Bool.false_eq_true, ite_false, ite_true]
  · exact_mod_cast hm.ne'
  · exact neg_ne_zero.mpr (by exact_mod_cast hm.ne')

theorem typeISecondDIFrequency_injective (negative : Bool) :
    Function.Injective (typeISecondDIFrequency negative) := by
  intro m n h
  cases negative <;> simp only [typeISecondDIFrequency, Bool.false_eq_true, ite_false, ite_true] at h
  · exact Int.natCast_inj.mp h
  · exact Int.natCast_inj.mp (neg_injective h)

/-- The native WF coefficient, supported on the one original fixed auxiliary level. -/
def typeISecondDICoefficient {U V : ℝ} (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (u : ℕ)
    (negative : Bool) (q : DIAverage.coprimeDyadicPairs U V) (m : ℕ) : ℂ :=
  if q.val.val.1 = u then
    typeIFirstNativeB f d R₀ H₀ ξ R H F α β A q.val.val.2 (typeISecondDIFrequency negative m)
  else 0

theorem typeISecondDICoefficient_energy_le {U V : ℝ} (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F)
    (A : ℤ) (u : ℕ) (negative : Bool) (Q : ℝ) :
    DIMellin.columnEnergy Q (typeISecondDICoefficient (U := U) (V := V)
      f d R₀ H₀ ξ R H F α β A u negative) ≤
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
          typeIFirstRowCarrier R H F α β) A) A := by
  classical
  let T : Finset (DIAverage.coprimeDyadicPairs U V) := univ.filter (fun q ↦ q.val.val.1 = u)
  let K := T ×ˢ DIMellin.frequencyWindow Q
  let key (p : DIAverage.coprimeDyadicPairs U V × ℕ) : ℕ × ℤ :=
    (p.1.val.val.2, typeISecondDIFrequency negative p.2)
  have hinj : Set.InjOn key K := by
    intro p hp q hq he
    have hp' := mem_product.mp hp
    have hq' := mem_product.mp hq
    have hpu := (mem_filter.mp hp'.1).2
    have hqu := (mem_filter.mp hq'.1).2
    have hv : p.1.val.val.2 = q.1.val.val.2 := congrArg Prod.fst he
    have hm : p.2 = q.2 := typeISecondDIFrequency_injective negative (congrArg Prod.snd he)
    have hpq : p.1 = q.1 := Subtype.ext (Subtype.ext (Prod.ext (hpu.trans hqu.symm) hv))
    exact Prod.ext hpq hm
  let S := typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β
  calc
    _ = ∑ q ∈ T, ∑ m ∈ DIMellin.frequencyWindow Q,
        ‖typeIFirstNativeB f d R₀ H₀ ξ R H F α β A q.val.val.2
          (typeISecondDIFrequency negative m)‖ ^ 2 := by
      unfold DIMellin.columnEnergy typeISecondDICoefficient T
      rw [sum_filter]
      apply sum_congr rfl
      intro q hq
      by_cases hu : q.val.val.1 = u <;> simp only [hu, ite_true, ite_false, norm_zero,
        zero_pow (by decide : 2 ≠ 0), sum_const_zero]
    _ = ∑ k ∈ K.image key,
        ‖typeIFirstNativeSubB f d R₀ H₀ ξ (typeIFirstOffDiagonal S A) A k‖ ^ 2 := by
      rw [sum_image hinj, sum_product]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro m hm
      dsimp only [key]
      rw [typeIFirstNativeSubB_offDiagonal f d R₀ H₀ ξ S A _ _
        (typeISecondDIFrequency_ne_zero negative (DIMellin.frequencyWindow_pos hm))]
      rw [typeIFirstNativeSubB_native]
    _ ≤ _ := typeIFirstCoefficientEnergy_box_le f d R₀ H₀ ξ (typeIFirstOffDiagonal S A) A _

end

end Erdos287.PairPrimeMoment
