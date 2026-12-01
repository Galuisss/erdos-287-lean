import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Source

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical

set_option backward.isDefEq.respectTransparency false

theorem typeISecond_window_pnats_sum (V : ℝ) (G : ℕ → ℂ) :
    (∑ v ∈ typeISecondWindowPNats V, G (v : ℕ)) =
      ∑ v ∈ frequencyWindow V, G v := by
  apply sum_bij (fun (v : ℕ+) _ => (v : ℕ))
  · intro v hv
    exact mem_subtype.mp hv
  · intro v hv w hw he
    exact Subtype.ext he
  · intro v hv
    exact ⟨⟨v, frequencyWindow_pos hv⟩, mem_subtype.mpr hv, rfl⟩
  · intro v hv
    rfl

theorem typeISecond_fixed_pair_source (D C P Q : ℝ) (u v : ℕ+)
    (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) :
    (∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
      B v (typeIFirstSignedFrequency negativeW w) *
        ∑ c ∈ typeISecondCompactPNats C,
          typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
            (DICutoff.schwartzPhi DICutoff.order) D C u v c
            (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h)) =
      typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u v
        (fun w => B v (typeIFirstSignedFrequency negativeW w)) := by
  rw [typeISecondCPairSource_finite]
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro w hw
  exact typeISecond_fixed_c_sum D C u v negativeH negativeW h w _

def typeISecondFixedSignedBlock (D C P Q V : ℝ) (u : ℕ+)
    (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) : ℂ :=
  ∑ v ∈ typeISecondWindowPNats V, ∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
    B v (typeIFirstSignedFrequency negativeW w) *
      ∑ c ∈ typeISecondCompactPNats C,
        typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C u v c
          (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h)

theorem typeISecond_fixed_signed_dictionary {U V : ℝ} (D C P Q : ℝ) (u : ℕ+)
    (hu : (u : ℕ) ∈ frequencyWindow U) (negativeH negativeW : Bool) (B : ℕ → ℤ → ℂ) :
    typeISecondFixedSignedBlock D C P Q V u negativeH negativeW B =
      typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
        (typeISecondFixedCoefficient (U := U) (V := V) u negativeW B) := by
  unfold typeISecondFixedSignedBlock
  simp_rw [typeISecond_fixed_pair_source]
  apply (typeISecond_window_pnats_sum V (fun v : ℕ =>
    typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u v
      (fun w => B v (typeIFirstSignedFrequency negativeW w)))).trans
  rw [typeISecondCFullSwitch_fixed (U := U) (V := V) D C P Q negativeH negativeW u hu B]
  apply sum_congr rfl
  intro v hv
  by_cases huv : (u : ℕ).Coprime v
  · rw [if_pos huv]
  · rw [if_neg huv, typeISecondCPairSource_zero_of_not_coprime D C P Q _ _ _ _ _ huv]

theorem typeISecond_window_mem {U : ℝ} (u : ℕ+)
    (hu : U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U) : (u : ℕ) ∈ frequencyWindow U := by
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨u.pos, Nat.le_floor hu.2⟩, hu.1⟩

theorem typeISecond_native_fixed_signed_dictionary {U V : ℝ} (D C P Q : ℝ)
    (u : ℕ+) (hu : U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U)
    (negativeH negativeW : Bool) (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) :
    typeISecondFixedSignedBlock D C P Q V u negativeH negativeW
        (typeIFirstNativeB f d R₀ H₀ ξ R H F α β A) =
      if Bool.xor negativeH negativeW then
        typeISecondCOppositeFullSource D C P Q negativeH
          (typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negativeW)
      else typeISecondCSameSignFullSource D C P Q negativeH
        (typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negativeW) := by
  exact typeISecond_fixed_signed_dictionary D C P Q u (typeISecond_window_mem u hu)
    negativeH negativeW _

end
end Erdos287.PairPrimeMoment
