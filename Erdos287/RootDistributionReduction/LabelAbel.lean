import Erdos287.RootDistributionReduction.HBRootBilinear

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

def divisorRootAbel {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L R q : ℕ) (d f : Fin k → ℕ) : ℂ :=
  if rootCRTCompatible A U j d f q then
    let X := A.primeForm i L
    let Y := A.primeForm i R
    let Q := primeModulus A U i (addSiftingDivisor d j q) f
    let a := A.primeForm i (rootCRTResidue A U j d f q)
    vonMangoldtProgressionPrefix X Y Q a / (Real.log Y : ℂ) +
      ∑ t ∈ Finset.Ico X Y, vonMangoldtProgressionPrefix X t Q a *
        ((Real.log t : ℂ)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ) : ℂ)⁻¹)
  else 0

theorem divisorRootTest_normalizedMangoldt_Abel {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (L R q : ℕ) (d f : Fin k → ℕ) (hLR : L ≤ R) :
    (divisorRootTest A U j (Finset.Ioc L R) q d f
      (fun r ↦ normalizedMangoldt (A.primeForm i r)) : ℂ) = divisorRootAbel A U i j L R q d f := by
  classical
  have hXY : A.primeForm i L ≤ A.primeForm i R := by
    change A.primeSlopes i * L + 1 ≤ A.primeSlopes i * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  rw [divisorRootTest_eq_progression]
  unfold divisorRootAbel
  split_ifs with hc
  · simp only [complex_finset_sum, apply_ite, Complex.ofReal_zero]
    calc
      _ = ∑ m ∈ Finset.Ioc (A.primeForm i L) (A.primeForm i R),
          (ArithmeticFunction.vonMangoldt m : ℂ) *
            (if m ≡ A.primeForm i (rootCRTResidue A U j d f q)
              [MOD primeModulus A U i (addSiftingDivisor d j q) f] then 1 else 0) / (Real.log m : ℂ) := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [normalizedMangoldt, Complex.ofReal_div, mul_ite, mul_one, mul_zero, ite_div, zero_div]
      _ = _ := by
        have he := finite_mangoldt_partial_summation
          (fun m ↦ if m ≡ A.primeForm i (rootCRTResidue A U j d f q)
            [MOD primeModulus A U i (addSiftingDivisor d j q) f] then (1 : ℂ) else 0) _ _ hXY
        simpa only [mul_ite, mul_one, mul_zero, vonMangoldtProgressionPrefix] using he
  · rfl

attribute [local irreducible] sieveDimension M26

/-- Exact original λ_d λ_e and two-stage coefficients with the fixed CRT classes
and the complete finite Abel transform. `Q` may be any of the actual three ranges. -/
theorem mangoldtRangeRemainder_eq_label_Abel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) :
    (mangoldtRangeRemainder A e N hN L R Q : ℂ) =
      ∑ x ∈ rangeLabels A e N hN Q, (labelCoefficient A e N hN L R x : ℂ) *
        (divisorRootAbel A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L R x.2 x.1.1 x.1.2 -
          (LinearSieve.primeDensity x.2 : ℂ) *
            divisorRootAbel A (preSieveCutoff sieveDimension) (e (.inl 0)) (e (.inl 1)) L R 1 x.1.1 x.1.2) := by
  rw [mangoldtRangeRemainder_eq_divisorLabels A e N hN L R Q hQ, complex_finset_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Complex.ofReal_mul, rootLabelTest, Complex.ofReal_sub, Complex.ofReal_mul,
    divisorRootTest_normalizedMangoldt_Abel A _ _ _ L R _ _ _ hLR,
    divisorRootTest_normalizedMangoldt_Abel A _ _ _ L R _ _ _ hLR]

theorem rangeLabel_root_prime_unit {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (Q : Finset ℕ) {x : DivisorLabel sieveDimension} (hx : x ∈ rangeLabels A e N hN Q)
    (hc : rootCRTCompatible A (preSieveCutoff sieveDimension) (e (.inl 1)) x.1.1 x.1.2 x.2) :
    (A.primeForm (e (.inl 0)) (rootCRTResidue A (preSieveCutoff sieveDimension)
      (e (.inl 1)) x.1.1 x.1.2 x.2)).Coprime (labelModulus A e x) := by
  obtain ⟨hdf, hq⟩ := Finset.mem_product.mp hx
  obtain ⟨hd, hf⟩ := Finset.mem_product.mp hdf
  have hdi := (sieve_jointSmallCoefficients_support e _ _ (one_lt_of_M26_quarter_le hN) hd).2.2.1
  have hfi := (sieve_jointSmallCoefficients_support e _ _ (one_lt_of_M26_quarter_le hN) hf).2.2.1
  have hij : e (.inl 0) ≠ e (.inl 1) := by
    intro heq
    have hh := e.injective heq
    have hz : (0 : Fin 2) = 1 := Sum.inl.inj hh
    have hv := congrArg Fin.val hz
    norm_num at hv
  exact rootCRTResidue_prime_coprime A _ _ _ x.1.1 x.1.2 x.2 hij hdi hfi hc

end

end Erdos287.PairPrimeMoment
