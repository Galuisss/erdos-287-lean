import Erdos287.RootDistributionReduction.SmallArgumentFunctional
import Erdos287.RootDistributionReduction.CombinedBV

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem canonical_prime_modulus_le_cube_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {aux main : ℕ}
    (haux : (aux : ℝ) ≤ N ^ (2 * sieveDelta)) (hmain : (main : ℝ) ≤ N) :
    ((A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * main) : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hfixed := slope_preSieve_tiny_M26 A hD hN (e (.inl 0))
  calc
    _ = ((A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus) * (aux : ℝ) * main := by push_cast; ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 * sieveDelta) * N := by gcongr
    _ = N ^ (1 / (10 : ℝ) ^ 18 + 2 * sieveDelta + 1) := by
      nth_rw 3 [← Real.rpow_one N]
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [sieveDelta])
    _ = _ := Real.rpow_natCast _ _

theorem rootShortFactor_main_le_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (Q : Finset ℕ) (hQ : Q ⊆ fusedSieveCarrier N) (f : ArithmeticFunction ℂ) (short r : ℕ)
    (hr : rootShortFactor Q f short r ≠ 0) : (r * short : ℕ) ≤ N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hm := hQ (rootShortFactor_support Q f short r hr).2.1
  have hn := (mem_Icc.mp hm).2
  exact (show ((r * short : ℕ) : ℝ) ≤ ⌊N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)⌋₊ by exact_mod_cast hn).trans
    ((Nat.floor_le (by positivity : 0 ≤ N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2))).trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
        (by norm_num [DispersionExponents.sieveLevel, sieveDelta] : DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2 ≤ 1)).trans_eq
        (Real.rpow_one _)))

def actualRootPairSmallArgumentKloosterman {n : ℕ} (A : IntegerTemplate sieveDimension)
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
    rootPairSmallArgumentKloosterman (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e lam f aux₁ r₁ h.1.2.1) (retainedRootWFWeight A _ e lam f aux₂ r₂ h.2.2.1)
      N M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) V V β β
  else 0

theorem actualRootPairSmallArgument_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (Q : Finset ℕ) (hQ : Q ⊆ fusedSieveCarrier N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux₁ r₁ aux₂ r₂ : ℕ) (hrN₁ : (r₁ : ℝ) ≤ N ^ (3 : ℕ)) (hrN₂ : (r₂ : ℝ) ≤ N ^ (3 : ℕ))
    (V : Finset ℕ) (β : ℕ → ℂ) :
    ‖actualRootPairKloosterman A e N hN (rootShortFactor Q f short) short aux₁ r₁ aux₂ r₂ M V β -
      actualRootPairSmallArgumentKloosterman A e N hN (rootShortFactor Q f short) short aux₁ r₁ aux₂ r₂ M V β‖ ≤
      (∑ v ∈ V, ‖β v‖) ^ 2 * N ^ (-187 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  unfold actualRootPairKloosterman actualRootPairSmallArgumentKloosterman
  by_cases h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂
  · simp only [dite_eq_left h]
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    by_cases hr₁ : rootShortFactor Q f short r₁ = 0
    · simp only [rootPairKloostermanSum, rootPairSmallArgumentKloosterman, retainedRootWFWeight,
        squarefreeArithmeticFactor_apply, hr₁, ite_self, mul_zero, zero_mul, sum_const_zero, sub_self, norm_zero]
      positivity
    by_cases hr₂ : rootShortFactor Q f short r₂ = 0
    · simp only [rootPairKloostermanSum, rootPairSmallArgumentKloosterman, retainedRootWFWeight,
        squarefreeArithmeticFactor_apply, hr₂, ite_self, mul_zero, star_zero, zero_mul, sum_const_zero, sub_self, norm_zero]
      positivity
    have hnorm (r : ℕ) : ‖rootShortFactor Q f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6) :=
      (rootShortFactor_norm Q f short r).trans (hf r)
    have hmass₁ := actual_retainedRootWFWeight_l1_M26 A _ e hN _ hnorm aux₁ r₁ h.1.1 h.1.2.1 h.1.2.2.1
      (Nat.pos_of_mul_pos_right h.1.2.2.2.1) hrN₁
    have hmass₂ := actual_retainedRootWFWeight_l1_M26 A _ e hN _ hnorm aux₂ r₂ h.2.1 h.2.2.1 h.2.2.2.1
      (Nat.pos_of_mul_pos_right h.2.2.2.2.1) hrN₂
    apply (rootPairKloosterman_small_window_error_M26 _ _ _ _ hN hM hMN _ _
      (canonical_prime_modulus_le_cube_M26 A e hD hN h.1.2.2.1 (rootShortFactor_main_le_M26 A e N hN Q hQ f short r₁ hr₁))
      (canonical_prime_modulus_le_cube_M26 A e hD hN h.2.2.2.1 (rootShortFactor_main_le_M26 A e N hN Q hQ f short r₂ hr₂)) _ _
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2 ha)
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 ha) V V β β).trans
    have hm := mul_le_mul hmass₁ hmass₂ (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    have hp : (N ^ (2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18)) * N ^ (-188 : ℝ) ≤ N ^ (-187 : ℝ) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)
    have hb := (mul_le_mul_of_nonneg_right hm (show 0 ≤ N ^ (-188 : ℝ) by positivity)).trans hp
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hb (show 0 ≤ (∑ v ∈ V, ‖β v‖) * ∑ v ∈ V, ‖β v‖ by positivity)
  · simp only [dite_eq_right h, sub_self, norm_zero]
    positivity

def actualSmoothRowSmallArgumentKloosterman {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
    actualRootPairSmallArgumentKloosterman A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

theorem actualSmoothRowSmallArgument_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (Q : Finset ℕ) (hQ : Q ⊆ fusedSieveCarrier N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ))
    (V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) :
    ‖actualSmoothRowKloosterman A e N hN (rootShortFactor Q f short) T V β short M -
      actualSmoothRowSmallArgumentKloosterman A e N hN (rootShortFactor Q f short) T V β short M‖ ≤
      (∑ v ∈ V, ‖β v‖) ^ 2 * N ^ (-180 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  unfold actualSmoothRowKloosterman actualSmoothRowSmallArgumentKloosterman
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
        (∑ v ∈ V, ‖β v‖) ^ 2 * N ^ (-187 : ℝ) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      have hm := (mem_pairLabelCarrier _ _ d).mp hd
      exact actualRootPairSmallArgument_error_M26 A e hD hN hM hMN Q hQ f hf short _ _ _ _
        (hT _ hm.2.1).2 (hT _ hm.2.2.2).2 V β
    _ ≤ N ^ (7 : ℕ) * ((∑ v ∈ V, ‖β v‖) ^ 2 * N ^ (-187 : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (actual_pairLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN) T hT) (by positivity)
    _ = _ := by
      have he : N ^ (7 : ℕ) * N ^ (-187 : ℝ) = N ^ (-180 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hN0]
        norm_num
      calc
        _ = (∑ v ∈ V, ‖β v‖) ^ 2 * (N ^ (7 : ℕ) * N ^ (-187 : ℝ)) := by ring
        _ = _ := by rw [he]

end

end Erdos287.PairPrimeMoment
