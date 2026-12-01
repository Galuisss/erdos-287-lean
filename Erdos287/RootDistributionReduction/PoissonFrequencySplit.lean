import Erdos287.RootDistributionReduction.FullRowPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

def productRootPairFrequencyParts {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ) : ℂ × ℂ :=
  (∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) * productRootDensity M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂,
   ∑ a ∈ S, ∑ b ∈ T, (C a * star (D b)) *
     ∑ h ∈ (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊).erase 0,
       productRootFrequency M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ h)

theorem productRootPairTruncation_split {α β : Type*} (S : Finset α) (T : Finset β)
    (C : α → ℂ) (D : β → ℂ) (N M : ℝ) (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (c₁ : α → ℕ) (c₂ : β → ℕ) (v₁ v₂ : ℕ) :
    productRootPairTruncation S T C D N M q₁ q₂ c₁ c₂ v₁ v₂ =
      (productRootPairFrequencyParts S T C D N M q₁ q₂ c₁ c₂ v₁ v₂).1 +
      (productRootPairFrequencyParts S T C D N M q₁ q₂ c₁ c₂ v₁ v₂).2 := by
  classical
  unfold productRootPairTruncation productRootPairFrequencyParts
  simp only [← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  congr 1
  have hzero : (0 : ℤ) ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊ := by simp
  have hs := add_sum_erase (DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊)
    (fun h ↦ productRootFrequency M q₁ q₂ (c₁ a) (c₂ b) v₁ v₂ h) hzero
  rw [productRootFrequency_zero] at hs
  exact hs.symm

attribute [local irreducible] sieveDimension M26

def actualSmoothedRootPairFrequencyParts {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short v₁ v₂ aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) : ℂ × ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ then
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    let lam := sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)
    productRootPairFrequencyParts (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e lam f aux₁ r₁ h.1.2.1)
      (retainedRootWFWeight A _ e lam f aux₂ r₂ h.2.2.1) N M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) v₁ v₂
  else (0, 0)

theorem actualSmoothedRootPairTruncation_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short v₁ v₂ aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) :
    actualSmoothedRootPairTruncation A e N hN f short v₁ v₂ aux₁ r₁ aux₂ r₂ M =
      (actualSmoothedRootPairFrequencyParts A e N hN f short v₁ v₂ aux₁ r₁ aux₂ r₂ M).1 +
      (actualSmoothedRootPairFrequencyParts A e N hN f short v₁ v₂ aux₁ r₁ aux₂ r₂ M).2 := by
  classical
  unfold actualSmoothedRootPairTruncation actualSmoothedRootPairFrequencyParts
  split_ifs with h
  · letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    exact productRootPairTruncation_split _ _ _ _ _ _ _ _ _ _ _ _
  · exact (add_zero 0).symm

def actualSmoothRowFrequencyPart {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) (zero : Bool) : ℂ :=
  ∑ v₁ ∈ V, ∑ v₂ ∈ V, (β v₁ * star (β v₂)) *
    ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
      if zero then (actualSmoothedRootPairFrequencyParts A e N hN f short v₁ v₂
        (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M).1
      else (actualSmoothedRootPairFrequencyParts A e N hN f short v₁ v₂
        (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M).2

/-- The literal zero-frequency density and the complete finite nonzero-frequency
arithmetic sum, with every actual λ label retained. -/
theorem actualSmoothRowTruncation_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) :
    actualSmoothRowTruncation A e N hN f T V β short M =
      actualSmoothRowFrequencyPart A e N hN f T V β short M true +
      actualSmoothRowFrequencyPart A e N hN f T V β short M false := by
  simp only [actualSmoothRowTruncation, actualSmoothedCRTTruncation, actualSmoothRowFrequencyPart,
    actualSmoothedRootPairTruncation_split, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
    sum_add_distrib, mul_add]

end

end Erdos287.PairPrimeMoment
