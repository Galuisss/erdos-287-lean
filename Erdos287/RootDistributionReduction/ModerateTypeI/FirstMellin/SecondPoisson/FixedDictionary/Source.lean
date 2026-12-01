import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Index

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MaassPoincare DIAverage DIMellin DIBilinear
open scoped Classical SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

def typeISecondFixedCoefficient {U V : ℝ} (u : ℕ) (negativeW : Bool)
    (B : ℕ → ℤ → ℂ) (q : coprimeDyadicPairs U V) (w : ℕ) : ℂ :=
  if q.val.val.1 = u then B q.val.val.2 (typeIFirstSignedFrequency negativeW w) else 0

def typeISecondCFixedCell {u v : ℕ} (D C : ℝ) (negativeH opposite : Bool)
    (h w : ℕ) (b : ℂ) (c : MixedModulus u v) : ℂ :=
  (b * ((D / ((v : ℝ) * c.val) : ℝ) : ℂ) *
    mixedKloostermanSum c (w : ℤ) (typeIFirstSignedFrequency opposite h)) *
      typeISecondCPrimitiveKernel D C ((unitRegularSign negativeH : ℤ) : ℝ) h c

def typeISecondCPairSource (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) : ℂ :=
  ∑ h : frequencyWindow P, ∑ w : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli u v C,
      typeISecondCFixedCell D C negativeH opposite h w (B w) c

def typeISecondCFullSwitch {U V : ℝ} (D C P Q : ℝ) (negativeH opposite : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  if opposite then typeISecondCOppositeFullSource D C P Q negativeH B
  else typeISecondCSameSignFullSource D C P Q negativeH B

theorem typeISecondCPairSource_ite (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) (p : Prop) [Decidable p] :
    typeISecondCPairSource D C P Q negativeH opposite u v (fun w => if p then B w else 0) =
      if p then typeISecondCPairSource D C P Q negativeH opposite u v B else 0 := by
  by_cases hp : p <;>
    simp only [hp, ite_true, ite_false, typeISecondCPairSource, typeISecondCFixedCell,
      zero_mul, sum_const_zero]

theorem typeISecondCFullSwitch_eq_pairs {U V : ℝ} (D C P Q : ℝ) (negativeH opposite : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCFullSwitch D C P Q negativeH opposite B =
      ∑ q : coprimeDyadicPairs U V,
        typeISecondCPairSource D C P Q negativeH opposite q.val.val.1 q.val.val.2 (B q) := by
  cases opposite <;> rfl

attribute [local irreducible] typeISecondCPairSource

theorem typeISecondCFullSwitch_fixed {U V : ℝ} (D C P Q : ℝ)
    (negativeH negativeW : Bool) (u : ℕ) (hu : u ∈ frequencyWindow U) (B : ℕ → ℤ → ℂ) :
    typeISecondCFullSwitch D C P Q negativeH (Bool.xor negativeH negativeW)
      (typeISecondFixedCoefficient (U := U) (V := V) u negativeW B) =
      ∑ v ∈ frequencyWindow V, if u.Coprime v then
        typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u v
          (fun w => B v (typeIFirstSignedFrequency negativeW w)) else 0 := by
  rw [typeISecondCFullSwitch_eq_pairs]
  calc
    _ = ∑ q : coprimeDyadicPairs U V, if q.val.val.1 = u then
        typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u q.val.val.2
          (fun w => B q.val.val.2 (typeIFirstSignedFrequency negativeW w)) else 0 := by
      apply sum_congr rfl
      intro q hq
      change typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW)
        q.val.val.1 q.val.val.2
        (fun w => if q.val.val.1 = u then B q.val.val.2 (typeIFirstSignedFrequency negativeW w) else 0) = _
      rw [typeISecondCPairSource_ite]
      by_cases he : q.val.val.1 = u
      · simp only [ite_eq_left he]
        exact congrArg (fun a : ℕ =>
          typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) a q.val.val.2
            (fun w => B q.val.val.2 (typeIFirstSignedFrequency negativeW w))) he
      · simp only [ite_eq_right he]
    _ = _ := typeISecond_fixed_pair_sum (U := U) (V := V) u hu
      (fun v => typeISecondCPairSource D C P Q negativeH (Bool.xor negativeH negativeW) u v
        (fun w => B v (typeIFirstSignedFrequency negativeW w)))

theorem typeISecondCPairSource_finite (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) :
    typeISecondCPairSource D C P Q negativeH opposite u v B =
      ∑ h ∈ frequencyWindow P, ∑ w ∈ frequencyWindow Q,
        ∑ c ∈ typeISecondCCompactModuli u v C,
          typeISecondCFixedCell D C negativeH opposite h w (B w) c := by
  unfold typeISecondCPairSource
  apply typeISecond_sum_subtype_eq
  intro h
  apply typeISecond_sum_subtype_eq
  intro w
  rfl

theorem typeISecondCCompactModuli_empty_of_not_coprime (u v : ℕ) (C : ℝ) (huv : ¬u.Coprime v) :
    typeISecondCCompactModuli u v C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hcop := Int.isCoprime_iff_nat_coprime.mp c.property.2
  have hcop' : u.Coprime (v * c.val) := by simpa only [Int.natAbs_natCast] using hcop
  exact huv (hcop'.of_dvd_right (dvd_mul_right v c.val))

theorem typeISecondCPairSource_zero_of_not_coprime (D C P Q : ℝ) (negativeH opposite : Bool)
    (u v : ℕ) (B : ℕ → ℂ) (huv : ¬u.Coprime v) :
    typeISecondCPairSource D C P Q negativeH opposite u v B = 0 := by
  simp only [typeISecondCPairSource,
    typeISecondCCompactModuli_empty_of_not_coprime u v C huv, sum_empty, sum_const_zero]

theorem typeISecond_signed_cast (negative : Bool) (h : ℕ) :
    ((typeIFirstSignedFrequency negative h : ℤ) : ℝ) =
      ((unitRegularSign negative : ℤ) : ℝ) * (h : ℝ) := by
  cases negative <;> simp [typeIFirstSignedFrequency, unitRegularSign]

theorem typeISecond_fixed_cell (D C : ℝ) (u v c : ℕ+) (negativeH negativeW : Bool)
    (h w : ℕ) (b : ℂ) :
    b * typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C u v c
      (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h) =
      if hu : (u : ℕ).Coprime (DIPoisson.cellModulus v c) then
        typeISecondCFixedCell D C negativeH (Bool.xor negativeH negativeW) h w b
          (typeISecondMixedModulus u v c hu) else 0 := by
  unfold typeISecondMixedFrequency
  split_ifs with hu
  · rw [typeISecond_mixed_signs]
    unfold typeISecondCFixedCell typeISecondCPrimitiveKernel
    simp only [DIPoisson.cellModulus, PNat.mul_coe, Nat.cast_mul, Complex.real_smul,
      typeISecondMixedModulus, typeISecond_signed_cast]
    rw [show D / ((v : ℝ) * (c : ℝ)) *
        (((unitRegularSign negativeH : ℤ) : ℝ) * (h : ℝ)) =
        ((unitRegularSign negativeH : ℤ) : ℝ) * D * (h : ℝ) /
          ((v : ℝ) * (c : ℝ)) by ring]
    ring
  · simp only [mul_zero]

theorem typeISecond_fixed_c_sum (D C : ℝ) (u v : ℕ+) (negativeH negativeW : Bool)
    (h w : ℕ) (b : ℂ) :
    b * (∑ c ∈ typeISecondCompactPNats C,
      typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C u v c
        (typeIFirstSignedFrequency negativeW w) (typeIFirstSignedFrequency negativeH h)) =
      ∑ c ∈ typeISecondCCompactModuli (u : ℕ) (v : ℕ) C,
        typeISecondCFixedCell D C negativeH (Bool.xor negativeH negativeW) h w b c := by
  rw [mul_sum]
  simp_rw [typeISecond_fixed_cell]
  exact typeISecond_compact_reindex u v C _

end
end Erdos287.PairPrimeMoment
