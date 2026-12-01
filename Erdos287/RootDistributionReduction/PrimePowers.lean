import Erdos287.RootDistributionReduction.WeightBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients KernelIntegrals ZeroMomentMellin

def normalizedMangoldt (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m / Real.log m

theorem normalizedMangoldt_nonneg (m : ℕ) : 0 ≤ normalizedMangoldt m :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg m)

theorem normalizedMangoldt_sub_prime (m : ℕ) :
    normalizedMangoldt m - (if m.Prime then (1 : ℝ) else 0) =
      if ¬m.Prime then normalizedMangoldt m else 0 := by
  classical
  by_cases hp : m.Prime
  · have hl : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp only [normalizedMangoldt, hp, not_true_eq_false, ite_true, ite_false,
      ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hl, sub_self]
  · simp only [hp, not_false_eq_true, ite_true, ite_false, sub_zero]

theorem nonprimeNormalizedMangoldt_nonneg (m : ℕ) :
    0 ≤ (if ¬m.Prime then normalizedMangoldt m else 0) :=
  ite_nonneg (normalizedMangoldt_nonneg m) le_rfl

theorem nonprimeNormalizedMangoldt_le {m : ℕ} (hlog : 1 ≤ Real.log (m : ℝ)) :
    (if ¬m.Prime then normalizedMangoldt m else 0) ≤
      if ¬m.Prime then ArithmeticFunction.vonMangoldt m else 0 := by
  classical
  by_cases hp : m.Prime
  · simp only [hp, not_true_eq_false, ite_false, le_refl]
  · simp only [hp, not_false_eq_true, ite_true]
    exact div_le_self ArithmeticFunction.vonMangoldt_nonneg hlog

theorem primePowerTerm_le (P : Prop) [Decidable P] {m : ℕ} {w C : ℝ}
    (hw : 0 ≤ w) (hwC : w ≤ C) (hlog : 1 ≤ Real.log (m : ℝ)) :
    (if P then w * (if ¬m.Prime then normalizedMangoldt m else 0) else 0) ≤
      C * (if ¬m.Prime then ArithmeticFunction.vonMangoldt m else 0) := by
  have hΛ : 0 ≤ (if ¬m.Prime then ArithmeticFunction.vonMangoldt m else 0) := ite_nonneg ArithmeticFunction.vonMangoldt_nonneg le_rfl
  by_cases hp : P
  · rw [ite_eq_left hp]
    exact mul_le_mul hwC (nonprimeNormalizedMangoldt_le hlog) (nonprimeNormalizedMangoldt_nonneg _) (hw.trans hwC)
  · rw [ite_eq_right hp]
    exact mul_nonneg (hw.trans hwC) hΛ

theorem normalizedMangoldt_nonprime_support {m : ℕ} (hm : ¬m.Prime) (hΛ : normalizedMangoldt m ≠ 0) :
    ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ p ^ a = m := by
  have hne : ArithmeticFunction.vonMangoldt m ≠ 0 := by
    intro hz
    exact hΛ (by simp only [normalizedMangoldt, hz, zero_div])
  obtain ⟨p, a, hp, ha, hpow⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
  have hpNat : p.Prime := Nat.prime_iff.mpr hp
  have ha1 : a ≠ 1 := by
    intro h
    subst a
    simp only [pow_one] at hpow
    exact hm (hpow ▸ hpNat)
  exact ⟨p, a, hpNat, by omega, hpow⟩

theorem nonprime_mangoldt_sum_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, if ¬m.Prime then ArithmeticFunction.vonMangoldt m else 0) ≤
      2 * Real.sqrt M * Real.log M := by
  calc
    _ = Chebyshev.psi M - Chebyshev.theta M := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      simp only [Nat.floor_natCast, Finset.sum_filter]
      rfl
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hM)

theorem affine_nonprime_mangoldt_sum_le {k : ℕ} (A : IntegerTemplate k) (i : Fin k) (L R : ℕ) :
    (∑ r ∈ Finset.Ioc L R, if ¬(A.primeForm i r).Prime then ArithmeticFunction.vonMangoldt (A.primeForm i r) else 0) ≤
      2 * Real.sqrt (A.primeForm i R) * Real.log (A.primeForm i R) := by
  classical
  let f := fun m ↦ if ¬m.Prime then ArithmeticFunction.vonMangoldt m else 0
  have hsubset : (Finset.Ioc L R).image (A.primeForm i) ⊆ Finset.Icc 1 (A.primeForm i R) := by
    intro m hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_Icc.mpr ⟨(Nat.zero_le r).trans_lt (primeForm_gt_variable A i r), ?_⟩
    change A.primeSlopes i * r + 1 ≤ A.primeSlopes i * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.mem_Ioc.mp hr).2) 1
  calc
    _ = ∑ m ∈ (Finset.Ioc L R).image (A.primeForm i), f m := by
      rw [Finset.sum_image]
      intro r hr s hs heq
      have ha := A.primeSlopes_pos i
      change A.primeSlopes i * r + 1 = A.primeSlopes i * s + 1 at heq
      nlinarith
    _ ≤ ∑ m ∈ Finset.Icc 1 (A.primeForm i R), f m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun m _ _ ↦ by dsimp [f]; split_ifs <;> positivity)
    _ ≤ _ := nonprime_mangoldt_sum_le _ ((Nat.zero_le R).trans_lt (primeForm_gt_variable A i R))

attribute [local irreducible] sieveDimension M26

def mangoldtTwoStageMoment {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R,
    if r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
      rawSieveWeight A e N hN L R r * normalizedMangoldt (A.primeForm (e (.inl 0)) r) else 0

def primePowerCorrection {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R,
    if r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
      rawSieveWeight A e N hN L R r *
        (if ¬(A.primeForm (e (.inl 0)) r).Prime then normalizedMangoldt (A.primeForm (e (.inl 0)) r) else 0) else 0

theorem primePowerCorrection_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    0 ≤ primePowerCorrection A e N hN L R := by
  apply Finset.sum_nonneg
  intro r hr
  exact ite_nonneg (mul_nonneg (rawSieveWeight_nonneg A e N hN L R r) (nonprimeNormalizedMangoldt_nonneg _)) le_rfl

theorem mangoldtTwoStageMoment_sub_prime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    mangoldtTwoStageMoment A e N hN L R - twoStageMoment A e N hN L R = primePowerCorrection A e N hN L R := by
  classical
  unfold mangoldtTwoStageMoment twoStageMoment primePowerCorrection
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  unfold sourceWeight
  by_cases hw : r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus]
  · simp only [hw, ite_true]
    rw [← normalizedMangoldt_sub_prime]
    unfold rawSieveWeight IntegerTemplate.primeIndicator
    ring
  · simp only [hw, ite_false, zero_mul, sub_zero]

theorem primePowerCorrection_le_global {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) :
    primePowerCorrection A e N hN L R ≤
      N ^ (3 / (10 : ℝ) ^ 18) * (2 * Real.sqrt (A.primeForm (e (.inl 0)) R) * Real.log (A.primeForm (e (.inl 0)) R)) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hC : 0 ≤ N ^ (3 / (10 : ℝ) ^ 18) := Real.rpow_nonneg hN0.le _
  calc
    _ ≤ N ^ (3 / (10 : ℝ) ^ 18) *
        ∑ r ∈ Finset.Ioc L R, if ¬(A.primeForm (e (.inl 0)) r).Prime then
          ArithmeticFunction.vonMangoldt (A.primeForm (e (.inl 0)) r) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hrR : (r : ℝ) ≤ R := by exact_mod_cast (Finset.mem_Ioc.mp hr).2
      have hLr : (L : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le
      have hri : (r : ℝ) ≤ A.primeForm (e (.inl 0)) r := by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) r).le
      have hrN : (r : ℝ) ≤ 10 * N := hrR.trans hRN
      have hNr : N ≤ (A.primeForm (e (.inl 0)) r : ℝ) :=
        hNL.trans (hLr.trans hri)
      have hlog : 1 ≤ Real.log (A.primeForm (e (.inl 0)) r : ℝ) :=
        (one_le_log_of_M26_quarter_le hN).trans (Real.log_le_log (pos_of_M26_quarter_le hN) hNr)
      exact primePowerTerm_le _ (rawSieveWeight_nonneg A e N hN L R r)
        (rawSieveWeight_tiny_M26 A e hD hN L R hrN) hlog
    _ ≤ _ := mul_le_mul_of_nonneg_left (affine_nonprime_mangoldt_sum_le A (e (.inl 0)) L R) hC

private theorem primePower_scalar_budget_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {R : ℕ} (hRN : (R : ℝ) ≤ 10 * N) :
    N ^ (3 / (10 : ℝ) ^ 18) * (2 * Real.sqrt (A.primeForm i R) * Real.log (A.primeForm i R)) ≤ N ^ (9 / 10 : ℝ) := by
  let C := N ^ (1 / 1000 : ℝ)
  let X := (A.primeForm i R : ℝ)
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hC0 : 0 ≤ C := Real.rpow_nonneg hN0.le _
  have hX0 : 0 < X := by
    dsimp only [X]
    exact_mod_cast (Nat.zero_le R).trans_lt (primeForm_gt_variable A i R)
  have hlogN := one_le_log_of_M26_quarter_le hN
  have hlogC : Real.log N ≤ C := by
    have hp : 1 + Real.log N ≤ (1 + Real.log N) ^ (2 * (sieveDimension - 1)) := by
      have hh := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log N by linarith)
        (show 1 ≤ 2 * (sieveDimension - 1) by have := sieveDimension_ge_26; omega)
      simpa only [pow_one] using hh
    exact (show Real.log N ≤ 1 + Real.log N by linarith).trans (hp.trans (zeroMoment_logarithmic_loss hN))
  have hC4 : 4 ≤ C := (by norm_num : (4 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2
  have hXupper : X ≤ N ^ (101 / 100 : ℝ) :=
    (primeForm_endpoint_bounds_M26 A hD hN i hRN).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hsqrt : Real.sqrt X ≤ N ^ (51 / 100 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (N ^ (101 / 100 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hX0.le hXupper (by norm_num)
      _ = N ^ ((101 / 100 : ℝ) * (1 / 2)) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hlogX : Real.log X ≤ 2 * C := by
    have hh := Real.log_le_log hX0 hXupper
    rw [Real.log_rpow hN0] at hh
    have hm := mul_le_mul_of_nonneg_left hlogC (by norm_num : (0 : ℝ) ≤ 101 / 100)
    nlinarith only [hh, hm, hC0]
  have hlogX0 : 0 ≤ Real.log X := Real.log_natCast_nonneg _
  have hsmall : N ^ (3 / (10 : ℝ) ^ 18) ≤ C := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  calc
    _ ≤ C * (2 * N ^ (51 / 100 : ℝ) * (2 * C)) := by gcongr
    _ = 4 * (C ^ 2 * N ^ (51 / 100 : ℝ)) := by ring
    _ ≤ C * (C ^ 2 * N ^ (51 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right hC4 (by positivity)
    _ = C ^ 3 * N ^ (51 / 100 : ℝ) := by ring
    _ = N ^ ((3 / 1000 : ℝ) + 51 / 100) := by
      dsimp [C]
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

theorem weighted_normalizedMangoldt_prime_error_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) (L R : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) (w : ℕ → ℝ)
    (hw : ∀ r ∈ Finset.Ioc L R, 0 ≤ w r)
    (hbound : ∀ r ∈ Finset.Ioc L R, w r ≤ N ^ (3 / (10 : ℝ) ^ 18)) :
    0 ≤ (∑ r ∈ Finset.Ioc L R, w r * normalizedMangoldt (A.primeForm i r)) -
        ∑ r ∈ Finset.Ioc L R, w r * A.primeIndicator i r ∧
    (∑ r ∈ Finset.Ioc L R, w r * normalizedMangoldt (A.primeForm i r)) -
        (∑ r ∈ Finset.Ioc L R, w r * A.primeIndicator i r) ≤ N ^ (9 / 10 : ℝ) := by
  classical
  have heq : (∑ r ∈ Finset.Ioc L R, w r * normalizedMangoldt (A.primeForm i r)) -
      (∑ r ∈ Finset.Ioc L R, w r * A.primeIndicator i r) =
      ∑ r ∈ Finset.Ioc L R, w r * (if ¬(A.primeForm i r).Prime then normalizedMangoldt (A.primeForm i r) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [show w r * normalizedMangoldt (A.primeForm i r) - w r * A.primeIndicator i r =
      w r * (normalizedMangoldt (A.primeForm i r) - (if (A.primeForm i r).Prime then 1 else 0)) by
        unfold IntegerTemplate.primeIndicator; ring, normalizedMangoldt_sub_prime]
  rw [heq]
  refine ⟨Finset.sum_nonneg (fun r hr ↦ mul_nonneg (hw r hr) (nonprimeNormalizedMangoldt_nonneg _)), ?_⟩
  have hC : 0 ≤ N ^ (3 / (10 : ℝ) ^ 18) := Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _
  calc
    _ ≤ N ^ (3 / (10 : ℝ) ^ 18) *
        ∑ r ∈ Finset.Ioc L R, if ¬(A.primeForm i r).Prime then ArithmeticFunction.vonMangoldt (A.primeForm i r) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hLr : (L : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le
      have hri : (r : ℝ) ≤ A.primeForm i r := by exact_mod_cast (primeForm_gt_variable A i r).le
      have hlog : 1 ≤ Real.log (A.primeForm i r : ℝ) := (one_le_log_of_M26_quarter_le hN).trans
        (Real.log_le_log (pos_of_M26_quarter_le hN) (hNL.trans (hLr.trans hri)))
      simpa only [ite_true] using primePowerTerm_le True (hw r hr) (hbound r hr) hlog
    _ ≤ N ^ (3 / (10 : ℝ) ^ 18) * (2 * Real.sqrt (A.primeForm i R) * Real.log (A.primeForm i R)) :=
      mul_le_mul_of_nonneg_left (affine_nonprime_mangoldt_sum_le A i L R) hC
    _ ≤ _ := primePower_scalar_budget_M26 A hD hN i hRN

theorem primePowerCorrection_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) :
    0 ≤ primePowerCorrection A e N hN L R ∧ primePowerCorrection A e N hN L R ≤ N ^ (9 / 10 : ℝ) :=
  ⟨primePowerCorrection_nonneg A e N hN L R,
    (primePowerCorrection_le_global A e hD hN L R hNL hRN).trans (primePower_scalar_budget_M26 A hD hN (e (.inl 0)) hRN)⟩

theorem mangoldtTwoStageMoment_prime_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) :
    |mangoldtTwoStageMoment A e N hN L R - twoStageMoment A e N hN L R| ≤ N ^ (9 / 10 : ℝ) := by
  rw [mangoldtTwoStageMoment_sub_prime, abs_of_nonneg (primePowerCorrection_nonneg A e N hN L R)]
  exact (primePowerCorrection_bound_M26 A e hD hN L R hNL hRN).2

end

end Erdos287.PairPrimeMoment
