import Erdos287.RootDistributionReduction.FusedRanges

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def rhoSieveCarrier (N : ℝ) : Finset ℕ := Finset.Icc 1 ⌊N ^ (4 * sieveDelta ^ 2)⌋₊

theorem actualRhoCoefficient_mem_carrier (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d : ℕ} (hd : actualRhoCoefficient A N d ≠ 0) :
    d ∈ rhoSieveCarrier N := by
  have hs := rhoExpandedCoefficient_support _ _ (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) hd
  exact Finset.mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2.1⟩

theorem joint_weight_eq_retained_rho {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (r : ℕ) :
    (A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r : ℂ) =
      ((retainedDivisorSum A e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) r : ℝ) : ℂ) ^ 2 *
        ∑ d ∈ rhoSieveCarrier N, if d ∣ A.primeForm (e (.inl 1)) r then actualRhoCoefficient A N d else 0 := by
  have hm : A.primeForm (e (.inl 1)) r ≠ 0 := ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)).ne'
  rw [← complex_sum_divisors_eq_carrier _ (rhoSieveCarrier N) (fun d hd ↦ actualRhoCoefficient_mem_carrier A hN hd) hm,
    actualRhoCoefficient, rhoExpandedCoefficient_divisor_sum]
  rw [sieveJointSmallCoefficients, jointSmall_maynardWeight_factorization]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, sieveMarkedCoefficients, sieveCoefficients]

theorem singleTestMass_eq_retained_rho {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) :
    (singleTestMass A e N hN L R g : ℂ) =
      ∑ d ∈ rhoSieveCarrier N, actualRhoCoefficient A N d * (retainedRootTest A e N hN L R g d : ℂ) := by
  unfold singleTestMass baseSieveWeight retainedRootTest
  have he := finite_moment_fusion (Finset.Ioc L R) (rhoSieveCarrier N)
    (fun r ↦ A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r)
    (fun _ ↦ (1 : ℝ))
    (fun r ↦ retainedDivisorSum A e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) r) g
    (actualRhoCoefficient A N)
    (fun r ↦ r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus])
    (fun q r ↦ q ∣ A.primeForm (e (.inl 1)) r)
    (fun r hr ↦ by simpa only [mul_one] using joint_weight_eq_retained_rho A e N hN r)
  simpa only [mul_one] using he

/-- The complete signed error on the original q carrier, with every ρ divisor
in its actual one-dimensional coefficient and both BFM marked coordinates unit. -/
def retainedFusedSignedRange {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) : ℂ :=
  (∑ d ∈ fusedSieveCarrier N, rangeRhoTwoStageCoefficient A e N hN L R Q d *
    (retainedRootTest A e N hN L R g d : ℂ)) -
    ((∑ q ∈ Q, actualCoefficient A e N hN L R q * LinearSieve.primeDensity q : ℝ) : ℂ) *
      ∑ d ∈ rhoSieveCarrier N, actualRhoCoefficient A N d * (retainedRootTest A e N hN L R g d : ℂ)

theorem signed_range_eq_retainedFusedSignedRange {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (g : ℕ → ℝ) :
    ((∑ q ∈ Q, actualCoefficient A e N hN L R q *
      (rootTestMass A e N hN L R g q - LinearSieve.primeDensity q * singleTestMass A e N hN L R g) : ℝ) : ℂ) =
      retainedFusedSignedRange A e N hN L R Q g := by
  rw [signed_range_eq_retained_fused A e N hN L R Q hQ g, singleTestMass_eq_retained_rho]
  rfl

end

end Erdos287.PairPrimeMoment
