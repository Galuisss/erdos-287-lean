import Erdos287.PairPrimeMoment.FactorableRemainder
import Erdos287.RootDistributionReduction.FiniteConvolution
import Erdos287.Selberg.SquareExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper Finset

def rhoExpandedCoefficient (W y : ℕ) (a N : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun d ↦ (BoundingSieve.lambdaSquared (BFMCoefficients.smallPrimeCoefficient W y a N) d : ℂ), by
    simp only [BoundingSieve.lambdaSquared, Nat.divisors_zero, Finset.sum_empty, Complex.ofReal_zero]⟩

theorem rhoExpandedCoefficient_divisor_sum (W y : ℕ) (a N : ℝ) (m : ℕ) :
    ∑ d ∈ m.divisors, rhoExpandedCoefficient W y a N d =
      (smallPrimeSquareWeight W y a N m : ℂ) := by
  change (∑ d ∈ m.divisors, (BoundingSieve.lambdaSquared (BFMCoefficients.smallPrimeCoefficient W y a N) d : ℂ)) = _
  rw [← complex_finset_sum, Selberg.sum_divisors_lambdaSquared]
  rfl

theorem rhoExpandedCoefficient_norm (W y : ℕ) (a N : ℝ) (d : ℕ) :
    ‖rhoExpandedCoefficient W y a N d‖ ≤ (d.divisors.card : ℝ) ^ 2 := by
  change ‖(BoundingSieve.lambdaSquared (BFMCoefficients.smallPrimeCoefficient W y a N) d : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ r ∈ d.divisors, ∑ s ∈ d.divisors,
        |if d = Nat.lcm r s then BFMCoefficients.smallPrimeCoefficient W y a N r *
          BFMCoefficients.smallPrimeCoefficient W y a N s else 0| := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum (fun _ _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ r ∈ d.divisors, ∑ s ∈ d.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro s hs
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (abs_smallPrimeCoefficient_le_one W y a N r)
          (abs_smallPrimeCoefficient_le_one W y a N s) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      · norm_num
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, pow_two]

theorem rhoExpandedCoefficient_support (W y : ℕ) {a N : ℝ} (ha : 0 < a) (hN : 1 < N)
    {d : ℕ} (hd : rhoExpandedCoefficient W y a N d ≠ 0) :
    0 < d ∧ (d : ℝ) ≤ N ^ (4 * a) ∧ d.Coprime W ∧ ∀ p ∈ d.primeFactors, p ≤ y := by
  have hreal : BoundingSieve.lambdaSquared (BFMCoefficients.smallPrimeCoefficient W y a N) d ≠ 0 :=
    Complex.ofReal_ne_zero.mp hd
  unfold BoundingSieve.lambdaSquared at hreal
  obtain ⟨r, hr, hrterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hreal
  obtain ⟨s, hs, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrterm
  split_ifs at hterm with heq
  · obtain ⟨hrne, hsne⟩ := mul_ne_zero_iff.mp hterm
    obtain ⟨hrpos, hrbound, hrW, hry⟩ := smallPrimeCoefficient_ne_zero_support W y ha hN hrne
    obtain ⟨hspos, hsbound, hsW, hsy⟩ := smallPrimeCoefficient_ne_zero_support W y ha hN hsne
    subst d
    have hprod : Nat.lcm r s ∣ r * s := Nat.lcm_dvd_mul r s
    have hcop : (r * s).Coprime W := hrW.mul_left hsW
    refine ⟨Nat.lcm_pos hrpos hspos, ?_, Nat.Coprime.of_dvd_left hprod hcop, ?_⟩
    · calc
        (Nat.lcm r s : ℝ) ≤ (r : ℝ) * s := by exact_mod_cast Nat.lcm_le_mul hrpos hspos
        _ ≤ N ^ (2 * a) * N ^ (2 * a) := mul_le_mul hrbound hsbound (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith : 0 ≤ N) _)
        _ = N ^ (4 * a) := by rw [← Real.rpow_add (by linarith : 0 < N)]; congr 1; ring
    · intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hprod
      rcases hpP.dvd_mul.mp hpd with hpr | hps
      · exact hry p (Nat.mem_primeFactors.mpr ⟨hpP, hpr, hrpos.ne'⟩)
      · exact hsy p (Nat.mem_primeFactors.mpr ⟨hpP, hps, hspos.ne'⟩)
  · exact (hterm rfl).elim

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def actualRhoCoefficient (A : IntegerTemplate sieveDimension) (N : ℝ) : ArithmeticFunction ℂ :=
  rhoExpandedCoefficient (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) (rhoPrimeCutoff N) (sieveDelta ^ 2) N

theorem actualFamily_rho_wellFactorable_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18 + 6)
      (N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2))
      (actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let E := N ^ (4 * sieveDelta ^ 2)
  let D := N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)
  have hE : 1 ≤ E := Real.one_le_rpow hN1 (by positivity)
  have hDE : E ^ 2 ≤ D := by
    dsimp [E, D]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DispersionExponents.sieveLevel, sieveDelta])
  have hlevel : D / E = N ^ DispersionExponents.sieveLevel := by
    dsimp [D, E]
    rw [← Real.rpow_sub hN0]
    congr 1
    ring
  have hw : DivisorWellFactorable (10 ^ 18 + 3) (D / E) (actualFamilyWeight A e N hN L R t) := by
    rw [hlevel]
    exact actualFamilyWeight_wellFactorable_M26 A e N hN L R t
  have hsupp : ∀ d, actualRhoCoefficient A N d ≠ 0 → (d : ℝ) ≤ E := fun d hd ↦
    (rhoExpandedCoefficient_support _ _ (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) hd).2.1
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    convolve_wellFactorable (actualFamilyWeight A e N hN L R t) (actualRhoCoefficient A N) hE hDE hw hsupp
      (rhoExpandedCoefficient_norm _ _ _ _)

end

end Erdos287.PairPrimeMoment
