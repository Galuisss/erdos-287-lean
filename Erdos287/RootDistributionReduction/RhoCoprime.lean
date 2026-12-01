import Erdos287.RootDistributionReduction.RhoConvolution

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper Finset

def rhoCoprimeCoefficient (W y : ℕ) (a N : ℝ) (B : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d ↦ if d.Coprime B then rhoExpandedCoefficient W y a N d else 0, by
    split_ifs <;> simp only [ArithmeticFunction.map_zero]⟩

theorem rhoCoprimeCoefficient_norm (W y : ℕ) (a N : ℝ) (B d : ℕ) :
    ‖rhoCoprimeCoefficient W y a N B d‖ ≤ (d.divisors.card : ℝ) ^ 2 := by
  change ‖if d.Coprime B then rhoExpandedCoefficient W y a N d else 0‖ ≤ _
  split_ifs
  · exact rhoExpandedCoefficient_norm W y a N d
  · simp only [norm_zero]; positivity

theorem rhoCoprimeCoefficient_support (W y : ℕ) {a N : ℝ} (ha : 0 < a) (hN : 1 < N) (B : ℕ)
    {d : ℕ} (hd : rhoCoprimeCoefficient W y a N B d ≠ 0) :
    0 < d ∧ (d : ℝ) ≤ N ^ (4 * a) ∧ d.Coprime W ∧ d.Coprime B ∧ ∀ p ∈ d.primeFactors, p ≤ y := by
  change (if d.Coprime B then rhoExpandedCoefficient W y a N d else 0) ≠ 0 at hd
  split_ifs at hd with hc
  · obtain ⟨hpos, hscale, hW, hprime⟩ := rhoExpandedCoefficient_support W y ha hN hd
    exact ⟨hpos, hscale, hW, hc, hprime⟩
  · exact (hd rfl).elim

/-- The compatibility filter on the retained auxiliary modulus is imposed on
the original ρ divisors before squaring, with exactly the same expanded coefficient. -/
theorem rhoCoprimeCoefficient_eq_square (W y : ℕ) (a N : ℝ) (B d : ℕ) :
    rhoCoprimeCoefficient W y a N B d =
      (BoundingSieve.lambdaSquared (fun r ↦ if r.Coprime B then BFMCoefficients.smallPrimeCoefficient W y a N r else 0) d : ℂ) := by
  classical
  by_cases hdB : d.Coprime B
  · change (if d.Coprime B then (BoundingSieve.lambdaSquared (BFMCoefficients.smallPrimeCoefficient W y a N) d : ℂ) else 0) = _
    rw [ite_eq_left hdB]
    congr 1
    unfold BoundingSieve.lambdaSquared
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro s hs
    simp only [ite_eq_left (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors hr) hdB),
      ite_eq_left (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors hs) hdB)]
  · change (if d.Coprime B then rhoExpandedCoefficient W y a N d else 0) = _
    rw [ite_eq_right hdB]
    symm
    apply Complex.ofReal_eq_zero.mpr
    unfold BoundingSieve.lambdaSquared
    apply sum_eq_zero
    intro r hr
    apply sum_eq_zero
    intro s hs
    by_cases heq : d = Nat.lcm r s
    · rw [ite_eq_left heq]
      by_cases hrB : r.Coprime B <;> by_cases hsB : s.Coprime B
      · have hlcm : (Nat.lcm r s).Coprime B := Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul r s) (hrB.mul_left hsB)
        exact (hdB (heq ▸ hlcm)).elim
      all_goals simp only [hrB, hsB, ite_true, ite_false, zero_mul, mul_zero]
    · exact ite_eq_right heq

theorem rhoCoprimeCoefficient_divisor_sum (W y : ℕ) (a N : ℝ) (B m : ℕ) :
    ∑ d ∈ m.divisors, rhoCoprimeCoefficient W y a N B d =
      (((∑ d ∈ m.divisors, if d.Coprime B then BFMCoefficients.smallPrimeCoefficient W y a N d else 0) ^ 2 : ℝ) : ℂ) := by
  simp_rw [rhoCoprimeCoefficient_eq_square]
  rw [← complex_finset_sum, Selberg.sum_divisors_lambdaSquared]

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def actualRhoCoprimeCoefficient (A : IntegerTemplate sieveDimension) (N : ℝ) (B : ℕ) : ArithmeticFunction ℂ :=
  rhoCoprimeCoefficient (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) (rhoPrimeCutoff N) (sieveDelta ^ 2) N B

theorem actualFamily_rhoCoprime_wellFactorable_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R B : ℕ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18 + 6)
      (N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2))
      (actualFamilyWeight A e N hN L R t * actualRhoCoprimeCoefficient A N B) := by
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
  have hsupp : ∀ d, actualRhoCoprimeCoefficient A N B d ≠ 0 → (d : ℝ) ≤ E := fun d hd ↦
    (rhoCoprimeCoefficient_support _ _ (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) B hd).2.1
  simpa only [Nat.add_assoc, Nat.reduceAdd] using
    convolve_wellFactorable (actualFamilyWeight A e N hN L R t) (actualRhoCoprimeCoefficient A N B) hE hDE hw hsupp
      (rhoCoprimeCoefficient_norm _ _ _ _ B)

theorem rho_enlarged_exponent_lt_main :
    DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2 < DispersionExponents.level := by
  norm_num [DispersionExponents.sieveLevel, DispersionExponents.level, sieveDelta]

end

end Erdos287.PairPrimeMoment
