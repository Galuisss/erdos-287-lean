import Erdos287.RootDistributionReduction.NaturalProductCount
import Erdos287.RootDistributionReduction.CanonicalPoissonBudget
import Erdos287.RootDistributionReduction.CanonicalCoefficients

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

def smoothedRootColumnPair {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short v₁ v₂ aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) : ℂ :=
  ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
    (rootColumnCoefficient A U e lam f short u v₁ aux₁ r₁ * star (rootColumnCoefficient A U e lam f short u v₂ aux₂ r₂))

/-- The literal λ-labelled smooth pair is the fixed-root product count. -/
theorem smoothedRootColumnPair_eq_rootCount {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short v₁ v₂ aux₁ r₁ aux₂ r₂ : ℕ) {M : ℝ} (hM : 0 < M)
    [NeZero (r₁ * short)] [NeZero (r₂ * short)] (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (haux₁ : aux₁.Coprime (preSieveModulus U A.modulus)) (haux₁0 : 0 < aux₁)
    (haux₂ : aux₂.Coprime (preSieveModulus U A.modulus)) (haux₂0 : 0 < aux₂)
    (hmain₁ : (r₁ * short).Coprime (preSieveModulus U A.modulus * aux₁))
    (hmain₂ : (r₂ * short).Coprime (preSieveModulus U A.modulus * aux₂))
    (hslope₁ : (A.primeSlopes (e (.inl 1))).Coprime (r₁ * short))
    (hslope₂ : (A.primeSlopes (e (.inl 1))).Coprime (r₂ * short))
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short)))]
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short)))] :
    let S := retainedAuxiliaryRoots A e aux₁
    let T := retainedAuxiliaryRoots A e aux₂
    let C := retainedRootWFWeight A U e lam f aux₁ r₁ haux₁
    let D := retainedRootWFWeight A U e lam f aux₂ r₂ haux₂
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short))
    let c₁ := fun a ↦ canonicalPrimeResidue A U e aux₁ (r₁ * short) a haux₁ hmain₁
    let c₂ := fun a ↦ canonicalPrimeResidue A U e aux₂ (r₂ * short) a haux₂ hmain₂
    smoothedRootColumnPair A U e lam f short v₁ v₂ aux₁ r₁ aux₂ r₂ M =
      productRootPairCount S T C D M q₁ q₂ c₁ c₂ v₁ v₂ := by
  classical
  dsimp only
  rw [productRootPairCount_nat_finite _ _ _ _ hM _ _ _ _ v₁ v₂
    (fun a ha ↦ canonicalPrimeResidue_coprime A U e aux₁ (r₁ * short) a haux₁ hmain₁ hslope₁ ha)
    (fun a ha ↦ canonicalPrimeResidue_coprime A U e aux₂ (r₂ * short) a haux₂ hmain₂ hslope₂ ha)]
  unfold smoothedRootColumnPair
  apply sum_congr rfl
  intro u hu
  by_cases hu0 : 0 < u
  · have hprod₁ : 1 ≤ u * v₁ := Nat.mul_pos hu0 hv₁
    have hprod₂ : 1 ≤ u * v₂ := Nat.mul_pos hu0 hv₂
    rw [rootColumnCoefficient_canonical A U e lam f short u v₁ aux₁ r₁ hprod₁ haux₁ haux₁0 hmain₁ hslope₁,
      rootColumnCoefficient_canonical A U e lam f short u v₂ aux₂ r₂ hprod₂ haux₂ haux₂0 hmain₂ hslope₂]
    simp only [retainedRootWFWeight, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  · have hu0 : u = 0 := Nat.eq_zero_of_not_pos hu0
    rw [hu0, Nat.cast_zero, zero_div, DICutoff.schwartzPhi_apply,
      DICutoff.phi_eq_zero_left (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.ofReal_zero, zero_mul, zero_mul]

attribute [local irreducible] sieveDimension M26

theorem actual_smoothedRootColumnPair_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (aux₁ aux₂ r₁ r₂ short v₁ v₂ : ℕ) [NeZero (r₁ * short)] [NeZero (r₂ * short)]
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (haux₁ : Squarefree aux₁) (haux₂ : Squarefree aux₂)
    (hcop₁ : aux₁.Coprime (preSieveModulus U A.modulus))
    (hcop₂ : aux₂.Coprime (preSieveModulus U A.modulus))
    (hauxN₁ : (aux₁ : ℝ) ≤ N ^ (2 * sieveDelta)) (hauxN₂ : (aux₂ : ℝ) ≤ N ^ (2 * sieveDelta))
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrN₁ : (r₁ : ℝ) ≤ N ^ (3 : ℕ)) (hrN₂ : (r₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hmain₁ : (r₁ * short).Coprime (preSieveModulus U A.modulus * aux₁))
    (hmain₂ : (r₂ * short).Coprime (preSieveModulus U A.modulus * aux₂))
    (hslope₁ : (A.primeSlopes (e (.inl 1))).Coprime (r₁ * short))
    (hslope₂ : (A.primeSlopes (e (.inl 1))).Coprime (r₂ * short))
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short)))]
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short)))] :
    let lam := sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)
    let S := retainedAuxiliaryRoots A e aux₁
    let T := retainedAuxiliaryRoots A e aux₂
    let C := retainedRootWFWeight A U e lam f aux₁ r₁ hcop₁
    let D := retainedRootWFWeight A U e lam f aux₂ r₂ hcop₂
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short))
    let c₁ := fun a ↦ canonicalPrimeResidue A U e aux₁ (r₁ * short) a hcop₁ hmain₁
    let c₂ := fun a ↦ canonicalPrimeResidue A U e aux₂ (r₂ * short) a hcop₂ hmain₂
    ‖smoothedRootColumnPair A U e lam f short v₁ v₂ aux₁ r₁ aux₂ r₂ M -
      productRootPairTruncation S T C D N M q₁ q₂ c₁ c₂ v₁ v₂‖ ≤ N ^ (-89 : ℝ) := by
  dsimp only
  rw [smoothedRootColumnPair_eq_rootCount A U e _ f short v₁ v₂ aux₁ r₁ aux₂ r₂
    (zero_lt_one.trans_le hM) hv₁ hv₂ hcop₁ (Nat.pos_of_ne_zero haux₁.ne_zero) hcop₂ (Nat.pos_of_ne_zero haux₂.ne_zero)
    hmain₁ hmain₂ hslope₁ hslope₂]
  exact actual_canonical_root_pair_tail_M26 A U e hN hM hMN f hf aux₁ aux₂ r₁ r₂ short v₁ v₂
    haux₁ haux₂ hcop₁ hcop₂ hauxN₁ hauxN₂ hr₁ hr₂ hrN₁ hrN₂ hmain₁ hmain₂ hslope₁ hslope₂

end

end Erdos287.PairPrimeMoment
