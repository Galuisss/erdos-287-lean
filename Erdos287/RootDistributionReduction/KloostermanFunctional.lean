import Erdos287.RootDistributionReduction.DoubleRootCompletion
import Erdos287.RootDistributionReduction.PoissonFrequencySplit

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem root_pair_sum_exchange {α β γ : Type*} (P : Finset γ) (S : Finset α) (T : Finset β)
    (H : Finset ℤ) (B : γ → ℂ) (C : α → ℂ) (D : β → ℂ) (F : γ → α → β → ℤ → ℂ) :
    (∑ p ∈ P, B p * ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) * ∑ h ∈ H, F p a b h) =
      ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) * ∑ h ∈ H, ∑ p ∈ P, B p * F p a b h := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro p hp
  ring

def rootPairKloostermanSum {α β : Type*} (S : Finset α) (T : Finset β) (C : α → ℂ) (D : β → ℂ)
    (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂] (c₁ : α → ℕ) (c₂ : β → ℕ)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
    ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
      (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) * (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
        ((q₁ : ℂ)⁻¹ * (q₂ : ℂ)⁻¹ * ∑ m₁ : ZMod q₁, ∑ m₂ : ZMod q₂,
          shortFourierCoefficient V₁ β₁ q₁ m₁ * shortFourierCoefficient V₂ (fun v ↦ star (β₂ v)) q₂ m₂ *
            Kloosterman.sum (Nat.lcm q₁ q₂) (h : ZMod (Nat.lcm q₁ q₂))
              (completedRootPairFrequency q₁ q₂ (c₁ a) (c₂ b) m₁ m₂ : ZMod (Nat.lcm q₁ q₂)))

theorem rootPairFrequencyPart_eq_kloosterman {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (hc₁ : ∀ a ∈ S, (c₁ a).Coprime q₁) (hc₂ : ∀ b ∈ T, (c₂ b).Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    (∑ v₁ ∈ V₁, ∑ v₂ ∈ V₂, β₁ v₁ * star (β₂ v₂) *
      (productRootPairFrequencyParts S T C D N M q₁ q₂ c₁ c₂ v₁ v₂).2) =
      rootPairKloostermanSum S T C D N M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ := by
  unfold productRootPairFrequencyParts
  dsimp only
  have hp := sum_product V₁ V₂ (fun p : ℕ × ℕ ↦ β₁ p.1 * star (β₂ p.2) *
    ∑ a ∈ S, ∑ b ∈ T, C a * star (D b) *
      ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
        productRootFrequency M q₁ q₂ (c₁ a) (c₂ b) p.1 p.2 h)
  rw [← hp, root_pair_sum_exchange]
  unfold rootPairKloostermanSum
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  congr 1
  apply sum_congr rfl
  intro h hh
  rw [sum_product]
  exact productRootFrequency_short_completion M q₁ q₂ (c₁ a) (c₂ b) (hc₁ a ha) (hc₂ b hb) V₁ V₂ β₁ β₂ h

attribute [local irreducible] sieveDimension M26

/-- The actual full λ/WF root pair, with the two short columns completed. -/
def actualRootPairKloosterman {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ then
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    let lam := sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)
    rootPairKloostermanSum (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e lam f aux₁ r₁ h.1.2.1) (retainedRootWFWeight A _ e lam f aux₂ r₂ h.2.2.1)
      N M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) V V β β
  else 0

theorem actualRootPairKloosterman_eq_frequency_part {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualRootPairKloosterman A e N hN f short aux₁ r₁ aux₂ r₂ M V β =
      ∑ v₁ ∈ V, ∑ v₂ ∈ V, β v₁ * star (β v₂) *
        (actualSmoothedRootPairFrequencyParts A e N hN f short v₁ v₂ aux₁ r₁ aux₂ r₂ M).2 := by
  classical
  unfold actualRootPairKloosterman actualSmoothedRootPairFrequencyParts
  by_cases h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂
  · simp only [dite_eq_left h]
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    symm
    exact rootPairFrequencyPart_eq_kloosterman _ _ _ _ _ _ _ _ _ _
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2 ha)
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 ha) V V β β
  · simp only [dite_eq_right h, mul_zero, sum_const_zero]

def actualSmoothRowKloosterman {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
    actualRootPairKloosterman A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

theorem actualSmoothRowFrequencyPart_eq_kloosterman {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) :
    actualSmoothRowFrequencyPart A e N hN f T V β short M false = actualSmoothRowKloosterman A e N hN f T V β short M := by
  classical
  simp only [actualSmoothRowFrequencyPart, Bool.false_eq_true, ite_false, actualSmoothRowKloosterman,
    actualRootPairKloosterman_eq_frequency_part]
  have hp := sum_product V V (fun p : ℕ × ℕ ↦ β p.1 * star (β p.2) *
    ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
      (actualSmoothedRootPairFrequencyParts A e N hN f short p.1 p.2
        (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M).2)
  rw [← hp]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  exact sum_product _ _ _

end

end Erdos287.PairPrimeMoment
