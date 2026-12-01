import Erdos287.RootDistributionReduction.ProductRootExpansion
import Erdos287.RootDistributionReduction.RetainedRootCount
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

def retainedRootWFWeight {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (aux r : ℕ) (haux : aux.Coprime (preSieveModulus U A.modulus)) (a : ℕ) : ℂ :=
  (retainedRootCoefficient A U e lam aux a haux : ℂ) * squarefreeArithmeticFactor f r

theorem retainedRootWFWeight_l1 {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (aux r : ℕ) (haux : aux.Coprime (preSieveModulus U A.modulus)) :
    (∑ a ∈ retainedAuxiliaryRoots A e aux, ‖retainedRootWFWeight A U e lam f aux r haux a‖) =
      (∑ a ∈ retainedAuxiliaryRoots A e aux, |retainedRootCoefficient A U e lam aux a haux|) *
        ‖squarefreeArithmeticFactor f r‖ := by
  simp only [retainedRootWFWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, sum_mul]

attribute [local irreducible] sieveDimension M26

theorem actual_retainedRootWFWeight_l1_M26 {n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (aux r : ℕ) (haux : Squarefree aux) (hcop : aux.Coprime (preSieveModulus U A.modulus))
    (hauxN : (aux : ℝ) ≤ N ^ (2 * sieveDelta)) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a ∈ retainedAuxiliaryRoots A e aux,
      ‖retainedRootWFWeight A U e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r hcop a‖) ≤
      N ^ (2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  rw [retainedRootWFWeight_l1]
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
      mul_le_mul (actual_retainedRootCoefficient_l1_M26 A U e hN aux haux hcop hauxN)
        (actual_wf_factor_uniform_M26 hN f hf hr hrN) (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (pos_of_M26_quarter_le hN)]; congr 1; ring

/-- The complete fixed-root λ and WF weights pay the Poisson tail uniformly,
with the literal canonical prime moduli in both columns. -/
theorem actual_canonical_root_pair_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (aux₁ aux₂ r₁ r₂ short v₁ v₂ : ℕ) [NeZero (r₁ * short)] [NeZero (r₂ * short)]
    (haux₁ : Squarefree aux₁) (haux₂ : Squarefree aux₂)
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
    let S := retainedAuxiliaryRoots A e aux₁
    let T := retainedAuxiliaryRoots A e aux₂
    let C := retainedRootWFWeight A U e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₁ r₁ hcop₁
    let D := retainedRootWFWeight A U e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₂ r₂ hcop₂
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux₂ * (r₂ * short))
    let c₁ := fun a ↦ canonicalPrimeResidue A U e aux₁ (r₁ * short) a hcop₁ hmain₁
    let c₂ := fun a ↦ canonicalPrimeResidue A U e aux₂ (r₂ * short) a hcop₂ hmain₂
    ‖productRootPairCount S T C D M q₁ q₂ c₁ c₂ v₁ v₂ -
      productRootPairTruncation S T C D N M q₁ q₂ c₁ c₂ v₁ v₂‖ ≤ N ^ (-89 : ℝ) := by
  dsimp only
  have hN0 := pos_of_M26_quarter_le hN
  have hmass₁ := actual_retainedRootWFWeight_l1_M26 A U e hN f hf aux₁ r₁ haux₁ hcop₁ hauxN₁ hr₁ hrN₁
  have hmass₂ := actual_retainedRootWFWeight_l1_M26 A U e hN f hf aux₂ r₂ haux₂ hcop₂ hauxN₂ hr₂ hrN₂
  have hraw := productRootPair_tail_M26 (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
    (retainedRootWFWeight A U e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₁ r₁ hcop₁)
    (retainedRootWFWeight A U e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux₂ r₂ hcop₂)
    hN hM hMN _ _
    (fun a ↦ canonicalPrimeResidue A U e aux₁ (r₁ * short) a hcop₁ hmain₁)
    (fun a ↦ canonicalPrimeResidue A U e aux₂ (r₂ * short) a hcop₂ hmain₂) v₁ v₂
    (fun a ha ↦ canonicalPrimeResidue_coprime A U e aux₁ (r₁ * short) a hcop₁ hmain₁ hslope₁ ha)
    (fun a ha ↦ canonicalPrimeResidue_coprime A U e aux₂ (r₂ * short) a hcop₂ hmain₂ hslope₂ ha)
  apply hraw.trans
  calc
    _ ≤ (N ^ (2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18)) * N ^ (-90 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hmass₁ hmass₂ (sum_nonneg (fun _ _ ↦ norm_nonneg _)) (by positivity)) (by positivity)
    _ = N ^ (4 / (10 : ℝ) ^ 18 - 90) := by
      rw [← Real.rpow_add (pos_of_M26_quarter_le hN), ← Real.rpow_add (pos_of_M26_quarter_le hN)]
      congr 1
      ring
    _ ≤ N ^ (-89 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)

end

end Erdos287.PairPrimeMoment
