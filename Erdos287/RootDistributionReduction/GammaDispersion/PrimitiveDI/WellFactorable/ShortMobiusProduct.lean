import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobius
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticWeights
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticKernelSupport
import Erdos287.ProgressionDivisors.Packing

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem sharedShortMobiusRemainder_product_support (B s r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    sharedShortMobiusRemainder (B * B) s (r₁ * r₂) =
      if B < Nat.gcd s r₁ ∨ B < Nat.gcd s r₂ then sharedShortMobiusRemainder (B * B) s (r₁ * r₂) else 0 := by
  by_cases h : B < Nat.gcd s r₁ ∨ B < Nat.gcd s r₂
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact sharedShortMobiusRemainder_product_zero B s r₁ r₂ hr₁ hr₂
      (Nat.le_of_not_gt fun h₁ ↦ h (Or.inl h₁)) (Nat.le_of_not_gt fun h₂ ↦ h (Or.inr h₂))

theorem sharedShortMobiusRemainder_product_norm (B s r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ‖sharedShortMobiusRemainder (B * B) s (r₁ * r₂)‖ ≤
      2 * (r₁.divisors.card : ℝ) * r₂.divisors.card := by
  apply (sharedShortMobiusRemainder_norm_le (B * B) s (r₁ * r₂) (Nat.mul_pos hr₁ hr₂)).trans
  calc
    _ ≤ 2 * ((r₁.divisors.card * r₂.divisors.card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ProgressionDivisors.card_divisors_mul_le r₁ r₂)) (by norm_num)
    _ = _ := by push_cast; ring

theorem sharedShort_pair_weight_moebius (p q : Prop) [Decidable p] [Decidable q]
    (B s r₁ r₂ : ℕ) (a b : ℂ) :
    (if p ∧ r₁.Coprime s then a else 0) * star (if q ∧ r₂.Coprime s then b else 0) =
      a * star b * (if p ∧ q then
        sharedShortMobiusCutoff (B * B) s (r₁ * r₂) + sharedShortMobiusRemainder (B * B) s (r₁ * r₂) else 0) := by
  have hi : sharedShortMobiusCutoff (B * B) s (r₁ * r₂) + sharedShortMobiusRemainder (B * B) s (r₁ * r₂) =
      if r₁.Coprime s ∧ r₂.Coprime s then (1 : ℂ) else 0 := by
    unfold sharedShortMobiusRemainder
    have hc : s.Coprime (r₁ * r₂) ↔ r₁.Coprime s ∧ r₂.Coprime s := by
      rw [Nat.coprime_mul_iff_right]
      exact and_congr Nat.coprime_comm Nat.coprime_comm
    simp only [hc]
    ring
  rw [hi]
  have he := finite_pair_gated_weight_factor True True (p ∧ r₁.Coprime s) (q ∧ r₂.Coprime s) a b 1
  have hc : ((p ∧ r₁.Coprime s) ∧ (q ∧ r₂.Coprime s)) ↔
      (p ∧ q) ∧ (r₁.Coprime s ∧ r₂.Coprime s) := by tauto
  calc
    _ = a * star b * (if (p ∧ r₁.Coprime s) ∧ (q ∧ r₂.Coprime s) then 1 else 0) := by
      simpa only [ite_true, mul_one, true_and] using he
    _ = _ := by simp only [hc, ite_and]

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus actualDensityWeight

theorem actualSharedStaticPairWeight_pair_moebius {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}
    (P : Finset (ℕ × ℕ)) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (B s : ℕ) (i z : ActualDensityRoot A e N Aux WF 1) :
    actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s i *
        star (actualSharedStaticPairWeight P hN (coprimeWFFactor f s) s z) =
      actualDensityWeight hN f i * star (actualDensityWeight hN f z) *
        (if (i.1.val.2 * s, i.1.val.1) ∈ P ∧ (z.1.val.2 * s, z.1.val.1) ∈ P then
          sharedShortMobiusCutoff (B * B) s (i.1.val.2 * z.1.val.2) +
            sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2) else 0) := by
  rw [actualSharedStaticPairWeight_coprimeWF, actualSharedStaticPairWeight_coprimeWF]
  exact sharedShort_pair_weight_moebius _ _ B s i.1.val.2 z.1.val.2 _ _

end

end Erdos287.PairPrimeMoment
