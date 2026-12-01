import Erdos287.RootDistributionReduction.RhoCoprime

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper LinearSieve Finset

theorem sum_divisors_convolution_of_coprime_support (f g : ArithmeticFunction ℂ)
    (hcop : ∀ r, f r ≠ 0 → ∀ s, g s ≠ 0 → r.Coprime s) (m : ℕ) :
    (∑ q ∈ m.divisors, (f * g) q) = (∑ r ∈ m.divisors, f r) * ∑ s ∈ m.divisors, g s := by
  classical
  have he := complex_convolution_weighted_sum_eq_pairs f g m.divisors (fun _ ↦ (1 : ℂ))
  simp only [mul_one] at he
  rw [he]
  have hsubset : productPairDomain m.divisors ⊆ m.divisors ×ˢ m.divisors := by
    intro p hp
    have hpM := mem_productPairDomain.mp hp
    have hqm := Nat.dvd_of_mem_divisors hpM.2.2
    have hm0 := (Nat.mem_divisors.mp hpM.2.2).2
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right p.1 p.2).trans hqm, hm0⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left p.2 p.1).trans hqm, hm0⟩⟩
  calc
    _ = ∑ p ∈ m.divisors ×ˢ m.divisors, f p.1 * g p.2 := by
      apply Finset.sum_subset hsubset
      intro p hp hnP
      obtain ⟨hr, hs⟩ := Finset.mem_product.mp hp
      by_contra hterm
      obtain ⟨hf, hg⟩ := mul_ne_zero_iff.mp hterm
      have hmpos : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2
      have hrpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr) hmpos
      have hspos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hs) hmpos
      have hprod := (hcop p.1 hf p.2 hg).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_divisors hr) (Nat.dvd_of_mem_divisors hs)
      exact hnP (mem_productPairDomain.mpr ⟨hrpos, hspos, Nat.mem_divisors.mpr ⟨hprod, hmpos.ne'⟩⟩)
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul]; simp only [Finset.mul_sum]

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def actualTwoStageComplexCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    ArithmeticFunction ℂ :=
  twoStageArithmeticCoefficient (smallStageSieve A e N hN L R) (largeStagePrimes N) (primeCutoff N) N

theorem actualTwoStageComplexCoefficient_apply {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    actualTwoStageComplexCoefficient A e N hN L R q = (actualCoefficient A e N hN L R q : ℂ) := by
  rw [actualTwoStageComplexCoefficient, ← twoStageCoefficient_ofReal_eq_original _ _
    (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) q]
  rfl

theorem rho_coprime_actual_twoStage_support {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {r q : ℕ} (hr : actualRhoCoefficient A N r ≠ 0)
    (hq : actualTwoStageComplexCoefficient A e N hN L R q ≠ 0) : r.Coprime q := by
  obtain ⟨hrpos, hrN, hrW, hrprime⟩ := rhoExpandedCoefficient_support _ _
    (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) hr
  have hqreal : actualCoefficient A e N hN L R q ≠ 0 := by
    rw [actualTwoStageComplexCoefficient_apply] at hq
    exact Complex.ofReal_ne_zero.mp hq
  have hqdiv := twoStageCoefficient_support (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) (largeSieveLevel N) hqreal
  have hprime (p : ℕ) (hp : p ∈ siftingPrimes N) : r.Coprime p := by
    have hpP := (mem_siftingPrimes.mp hp).2.2
    apply (Nat.coprime_comm).mpr
    apply hpP.coprime_iff_not_dvd.mpr
    intro hpr
    have hpf : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpr, hrpos.ne'⟩
    exact (not_le_of_gt (mem_siftingPrimes.mp hp).1) (hrprime p hpf)
  have hsmall : r.Coprime (smallStageSieve A e N hN L R).prodPrimes :=
    Nat.coprime_prod_right_iff.mpr (fun p hp ↦ hprime p (Finset.mem_filter.mp hp).1)
  have hlarge : r.Coprime (largePrimeProduct (largeStagePrimes N)) :=
    Nat.coprime_prod_right_iff.mpr (fun p hp ↦ hprime p (Finset.mem_filter.mp hp).1)
  exact Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hqdiv) (hsmall.mul_right hlarge)

def actualRhoTwoStageCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    ArithmeticFunction ℂ := actualTwoStageComplexCoefficient A e N hN L R * actualRhoCoefficient A N

theorem actualTwoStageComplexCoefficient_divisor_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {m : ℕ} (hm : 0 < m) :
    ∑ q ∈ m.divisors, actualTwoStageComplexCoefficient A e N hN L R q = (actualUpperWeight A e N hN L R m : ℂ) := by
  simp_rw [actualTwoStageComplexCoefficient_apply]
  rw [← complex_finset_sum]
  congr 1
  exact sum_divisors_twoStageCoefficient (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) (largeSieveLevel N) (stage_products_coprime A e N hN L R) m hm

/-- The actual extra ρ square and original two-stage weight merge into one
Dirichlet coefficient, since their prime supports are disjoint. -/
theorem actualRhoTwoStageCoefficient_divisor_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {m : ℕ} (hm : 0 < m) :
    ∑ q ∈ m.divisors, actualRhoTwoStageCoefficient A e N hN L R q =
      (actualUpperWeight A e N hN L R m : ℂ) *
        (smallPrimeSquareWeight (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) (rhoPrimeCutoff N) (sieveDelta ^ 2) N m : ℂ) := by
  rw [actualRhoTwoStageCoefficient, sum_divisors_convolution_of_coprime_support _ _
    (fun q hq r hr ↦ (rho_coprime_actual_twoStage_support A e N hN L R hr hq).symm),
    actualTwoStageComplexCoefficient_divisor_sum A e N hN L R hm]
  rw [actualRhoCoefficient, rhoExpandedCoefficient_divisor_sum]

/-- Exact removal of the ρ coordinate from the auxiliary BFM tuple. -/
theorem joint_twoStage_weight_eq_retained_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R r : ℕ) :
    ((A.maynardWeight (sieveJointSmallCoefficients A e N (one_lt_of_M26_quarter_le hN)) r *
      actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r) : ℝ) : ℂ) =
      ((retainedDivisorSum A e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) r : ℝ) : ℂ) ^ 2 *
        ∑ q ∈ (A.primeForm (e (.inl 1)) r).divisors, actualRhoTwoStageCoefficient A e N hN L R q := by
  rw [actualRhoTwoStageCoefficient_divisor_sum A e N hN L R
    ((Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r))]
  rw [sieveJointSmallCoefficients, jointSmall_maynardWeight_factorization]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, sieveMarkedCoefficients, sieveCoefficients]
  ring

end

end Erdos287.PairPrimeMoment
