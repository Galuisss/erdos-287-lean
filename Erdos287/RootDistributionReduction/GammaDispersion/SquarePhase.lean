import Erdos287.RootDistributionReduction.GammaDispersion.Residues
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualRootRatioSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem pairSquareFrequency_eq_pairedResidue (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) :
    pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h =
      (Nat.lcm q₁ q₂ : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) *
        pairedResiduePhase q₁ q₂ c₁ c₂ m n h := by
  unfold pairDispersionFrequency periodicSchwartzFrequency pairedResiduePhase
  congr 1
  apply sum_congr rfl
  intro z hz
  dsimp only [pairDispersionResidue]
  simp only [ite_true]
  unfold productResidueCount
  split_ifs <;> simp_all

def pairedCRTPhase (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂] (h : ℤ) : ℂ :=
  if m.Coprime q₁ ∧ n.Coprime q₂ then
    if hc : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂] then
      ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) *
        (mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ m) (longInverseResidue q₂ c₂ n) hc :
          ZMod (Nat.lcm q₁ q₂))) else 0 else 0

theorem pairedResiduePhase_eq_crt (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (h : ℤ) :
    pairedResiduePhase q₁ q₂ c₁ c₂ m n h = pairedCRTPhase q₁ q₂ c₁ c₂ m n h := by
  unfold pairedResiduePhase pairedCRTPhase
  have he (z : ZMod (Nat.lcm q₁ q₂)) := double_product_indicator q₁ q₂ c₁ c₂ m n hc₁ hc₂
    (z.val : ℤ) (ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * z))
  simp only [Int.cast_natCast] at he
  simp_rw [he]
  by_cases hmn : m.Coprime q₁ ∧ n.Coprime q₂
  · simp only [ite_eq_left hmn]
    by_cases hcomp : longInverseResidue q₁ c₁ m ≡ longInverseResidue q₂ c₂ n [MOD Nat.gcd q₁ q₂]
    · simp only [dite_eq_left hcomp]
      let a := mergedRootResidue q₁ q₂ (longInverseResidue q₁ c₁ m) (longInverseResidue q₂ c₂ n) hcomp
      have ha (z : ZMod (Nat.lcm q₁ q₂)) :
          ((z.val : ℤ) ≡ (a : ℤ) [ZMOD Nat.lcm q₁ q₂]) ↔ z = (a : ZMod (Nat.lcm q₁ q₂)) := by
        rw [Int.natCast_modEq_iff, ← ZMod.natCast_eq_natCast_iff z.val a (Nat.lcm q₁ q₂)]
        simp only [ZMod.natCast_zmod_val]
      change (∑ z : ZMod (Nat.lcm q₁ q₂), if ((z.val : ℤ) ≡ (a : ℤ) [ZMOD Nat.lcm q₁ q₂]) then
        ZMod.stdAddChar ((h : ZMod (Nat.lcm q₁ q₂)) * z) else 0) = _
      simp_rw [ha]
      rw [sum_eq_single (a : ZMod (Nat.lcm q₁ q₂))]
      · simp only [ite_true]
        rfl
      · intro z hz hne
        exact ite_eq_right hne
      · simp
    · simp only [dite_eq_right hcomp, sum_const_zero]
  · simp only [ite_eq_right hmn, sum_const_zero]

theorem pairSquareFrequency_eq_crt (ψ : 𝓢(ℝ, ℂ))
    (q₁ q₂ c₁ c₂ m n : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) (h : ℤ) :
    pairDispersionFrequency (true, true) ψ q₁ q₂ c₁ c₂ m n h =
      (Nat.lcm q₁ q₂ : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) *
        pairedCRTPhase q₁ q₂ c₁ c₂ m n h := by
  rw [pairSquareFrequency_eq_pairedResidue, pairedResiduePhase_eq_crt _ _ _ _ _ _ hc₁ hc₂]

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualPairSquareFrequency_zero_of_not_short_modEq (i z : ActualDensityRoot A e N S T short)
    (ψ : 𝓢(ℝ, ℂ)) (m n : ℕ) (hmn : ¬ m ≡ n [MOD short]) (h : ℤ) :
    pairDispersionFrequency (true, true) ψ (actualDensityModulus i) (actualDensityModulus z)
      (actualDensityResidue i) (actualDensityResidue z) m n h = 0 := by
  rw [pairSquareFrequency_eq_crt _ _ _ _ _ _ _ (actualDensityResidue_coprime i) (actualDensityResidue_coprime z)]
  unfold pairedCRTPhase
  split_ifs with hunits hcompat
  · have hh := actualInverseCompatibility_implies_wf_modEq i z m n hunits.1 hunits.2 hcompat
    have hd : short ∣ Nat.gcd (i.1.val.2 * short) (z.1.val.2 * short) :=
      Nat.dvd_gcd (dvd_mul_left short _) (dvd_mul_left short _)
    exact (hmn (hh.of_dvd hd)).elim
  all_goals simp only [mul_zero]

end

end Erdos287.PairPrimeMoment
