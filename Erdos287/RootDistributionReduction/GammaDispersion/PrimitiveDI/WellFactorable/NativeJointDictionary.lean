import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Finite

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical

def sharedShortJointSignedCoefficient {U V : ℝ} (negativeW : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) (q : coprimeDyadicPairs U V) (w : ℕ) : ℂ :=
  B q.val.val.1 q.val.val.2 (typeIFirstSignedFrequency negativeW w)

def sharedShortJointSignedBlock (D C P Q U V : ℝ) (negativeH negativeW : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) : ℂ :=
  ∑ u ∈ typeISecondWindowPNats U,
    typeISecondFixedSignedBlock D C P Q V u negativeH negativeW (B u)

theorem sharedShort_joint_signed_dictionary {U V : ℝ} (D C P Q : ℝ)
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortJointSignedBlock D C P Q U V negativeH negativeW B =
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) := by
  unfold sharedShortJointSignedBlock
  have he : (∑ u ∈ typeISecondWindowPNats U,
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (typeISecondFixedCoefficient (U := U) (V := V) u negativeW (B u))) =
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B) := by
    simp_rw [typeISecondCFullSwitch_eq_pairs]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    have hmem : q.val.val.1 ∈ frequencyWindow U := (mem_product.mp q.val.property).1
    have hu : (∑ u ∈ typeISecondWindowPNats U,
        typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
          (typeISecondFixedCoefficient (U := U) (V := V) u negativeW (B u) q)) =
        ∑ u ∈ typeISecondWindowPNats U,
          if q.val.val.1 = (u : ℕ) then
            typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
              (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B q) else 0 := by
      apply sum_congr rfl
      intro u hu
      change typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
        (fun w ↦ if q.val.val.1 = (u : ℕ) then B u q.val.val.2 (typeIFirstSignedFrequency negativeW w) else 0) = _
      rw [typeISecondCPairSource_ite]
      by_cases h : q.val.val.1 = (u : ℕ)
      · simp only [ite_eq_left h]
        apply congrArg (typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2)
        funext w
        change B u q.val.val.2 (typeIFirstSignedFrequency negativeW w) =
          B q.val.val.1 q.val.val.2 (typeIFirstSignedFrequency negativeW w)
        rw [h]
      · simp only [ite_eq_right h]
    rw [hu]
    let z := typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) q.val.val.1 q.val.val.2
      (sharedShortJointSignedCoefficient (U := U) (V := V) negativeW B q)
    change (∑ u ∈ typeISecondWindowPNats U, if q.val.val.1 = (u : ℕ) then z else 0) = z
    rw [typeISecond_window_pnats_sum U (fun x ↦ if q.val.val.1 = x then z else 0)]
    simp only [sum_ite_eq, hmem, ite_true]
  apply Eq.trans _ he
  apply sum_congr rfl
  intro u hu
  exact typeISecond_fixed_signed_dictionary D C P Q u (mem_subtype.mp hu) negativeH negativeW (B u)

end

end Erdos287.PairPrimeMoment
