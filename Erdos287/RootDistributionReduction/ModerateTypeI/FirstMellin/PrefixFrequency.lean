import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualSplit
import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Prefix

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap

attribute [local irreducible] sieveDimension M26

 def unitWFCoprimePrefixFrequency {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (g : ArithmeticFunction ℂ)
    (P : Finset (ℕ × ℕ)) (R S K D : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ := by
  classical
  exact ∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
    ∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
        if (r * s, aux) ∈ P then ∑ v ∈ V, β v * F s aux r v else 0
    else 0

private theorem ite_sub_zero_rows (p : Prop) [Decidable p] (a b : ℂ) :
    (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
  split_ifs <;> ring

 theorem unitWFCoprimePrefixFrequency_sub {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (g : ArithmeticFunction ℂ)
    (P : Finset (ℕ × ℕ)) (R S K D : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (F G : ℕ → ℕ → ℕ → ℕ → ℂ) :
    unitWFCoprimePrefixFrequency e N hN g P R S K D V β (fun s aux r v ↦ F s aux r v - G s aux r v) =
      unitWFCoprimePrefixFrequency e N hN g P R S K D V β F -
        unitWFCoprimePrefixFrequency e N hN g P R S K D V β G := by
  unfold unitWFCoprimePrefixFrequency
  simp only [mul_sub, sum_sub_distrib, ite_sub_zero_rows]

 def unitWFCoprimePrefixCommonFrequency {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (R S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : ℕ → ℕ → ℕ → ℝ) : ℂ :=
  unitWFCoprimePrefixFrequency e N hN g P R S K D V β
    (fun s aux r v ↦ actualUnitSplitLabelCommonTruncation A e N hN f (ψ v) (H s aux r) s aux r v)

 def unitWFCoprimePrefixPrincipalFrequency {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (R S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : ℕ → ℕ → ℕ → ℝ) : ℂ :=
  unitWFCoprimePrefixFrequency e N hN g P R S K D V β
    (fun s aux r v ↦ actualUnitSplitLabelPrincipal A e N hN f (ψ v) (H s aux r) s aux r v)

 theorem unitWFCoprimePrefixCommonFrequency_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (R S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : ℕ → ℕ → ℕ → ℝ) :
    unitWFCoprimePrefixCommonFrequency A e N hN f g P R S K D V β ψ H =
      unitWFCoprimePrefixPrincipalFrequency A e N hN f g P R S K D V β ψ H -
        unitWFCoprimePrefixRamanujanCorrection A e N hN f g P R S K D V β ψ H := by
  unfold unitWFCoprimePrefixCommonFrequency unitWFCoprimePrefixPrincipalFrequency
  have he : (fun s aux r v ↦ actualUnitSplitLabelCommonTruncation A e N hN f (ψ v) (H s aux r) s aux r v) =
      (fun s aux r v ↦ actualUnitSplitLabelPrincipal A e N hN f (ψ v) (H s aux r) s aux r v -
        actualUnitLabelRamanujanCorrection A e N hN f (ψ v) (H s aux r) s aux r v) := by
    funext s aux r v
    exact actualUnitSplitLabelCommonTruncation_split A e N hN f (ψ v) (H s aux r) s aux r v
  rw [he, unitWFCoprimePrefixFrequency_sub]
  rfl

end

end Erdos287.PairPrimeMoment
