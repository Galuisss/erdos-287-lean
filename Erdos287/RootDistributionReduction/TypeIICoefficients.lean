import Erdos287.RootDistributionReduction.CRTLabelMass
import Erdos287.RootDistributionReduction.SquarefreeFusion

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions

/-- One actual squared-row column, after grouping the original retained
coefficient pairs by their merged product. -/
def rootColumnCoefficient {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) : ℂ :=
  (retainedCRTLabelCoefficient A U e lam (r * short) (u * v) aux : ℂ) * squarefreeArithmeticFactor f r

theorem rootColumnCoefficient_norm {k n H : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v)
    (hlam : ∀ d, |lam d| ≤ 1) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) :
    ‖rootColumnCoefficient A U e lam f short u v aux r‖ ≤
      (aux.divisors.card : ℝ) ^ 2 * (r.divisors.card : ℝ) ^ H := by
  rw [rootColumnCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (retainedCRTLabelCoefficient_abs_le A U e lam _ _ _ hm hlam)
    ((squarefreeArithmeticFactor_norm f r).trans (hf r)) (norm_nonneg _) (sq_nonneg _)

theorem divisorPower_mono_pos {q a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (q.divisors.card : ℝ) ^ a ≤ (q.divisors.card : ℝ) ^ b := by
  by_cases hq : q = 0
  · subst q
    simp only [Nat.divisors_zero, card_empty, Nat.cast_zero, zero_pow ha.ne', zero_pow (ha.trans_le hab).ne']
    exact le_rfl
  · exact pow_le_pow_right₀ (one_le_divisor_card hq) hab

theorem rootColumnCoefficient_norm_uniform {k n H J : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v)
    (hlam : ∀ d, |lam d| ≤ 1) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : 0 < H) (hHJ : H ≤ J) (hJ : 2 ≤ J) :
    ‖rootColumnCoefficient A U e lam f short u v aux r‖ ≤
      (aux.divisors.card : ℝ) ^ J * (r.divisors.card : ℝ) ^ J :=
  (rootColumnCoefficient_norm A U e lam f short u v aux r hm hlam hf).trans
    (mul_le_mul (divisorPower_mono_pos (by decide : 0 < 2) hJ)
      (divisorPower_mono_pos hH hHJ) (by positivity) (by positivity))

def rootPairLabelCoefficient {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v₁ v₂ : ℕ) (d : LabelRole → ℕ) : ℂ :=
  rootColumnCoefficient A U e lam f short u v₁ (d (false, false)) (d (false, true)) *
    star (rootColumnCoefficient A U e lam f short u v₂ (d (true, false)) (d (true, true)))

theorem prod_four_labels (d : LabelRole → ℕ) (J : ℕ) :
    (∏ role, ((d role).divisors.card : ℝ) ^ J) =
      (d (false, false)).divisors.card ^ J * (d (false, true)).divisors.card ^ J *
        ((d (true, false)).divisors.card ^ J * (d (true, true)).divisors.card ^ J) := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  ring

theorem rootPairLabelCoefficient_norm {k n H J : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v₁ v₂ : ℕ) (d : LabelRole → ℕ) (hm₁ : 1 ≤ u * v₁) (hm₂ : 1 ≤ u * v₂)
    (hlam : ∀ d, |lam d| ≤ 1) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : 0 < H) (hHJ : H ≤ J) (hJ : 2 ≤ J) :
    ‖rootPairLabelCoefficient A U e lam f short u v₁ v₂ d‖ ≤
      ∏ role, ((d role).divisors.card : ℝ) ^ J := by
  rw [rootPairLabelCoefficient, norm_mul, norm_star, prod_four_labels]
  exact mul_le_mul (rootColumnCoefficient_norm_uniform A U e lam f _ _ _ _ _ hm₁ hlam hf hH hHJ hJ)
    (rootColumnCoefficient_norm_uniform A U e lam f _ _ _ _ _ hm₂ hlam hf hH hHJ hJ)
    (norm_nonneg _) (by positivity)

/-- The support condition U=A_j*u from the actual outer-variable change is
kept literally when the coefficient is extended to the complete B5 domain. -/
def scaledRootPairLabelCoefficient {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (z : Index) (d : LabelRole → ℕ) : ℂ := by
  classical
  exact if A.primeSlopes (e (.inl 1)) ∣ z.1 then
    rootPairLabelCoefficient A U e lam f z.2.1 (z.1 / A.primeSlopes (e (.inl 1))) z.2.2.1 z.2.2.2 d else 0

theorem region_column_pos {ι : Type*} (R : Region ι) {z : Index} (hz : z ∈ R.domain) (col : Bool) :
    0 < z.1 ∧ 0 < z.column col := by
  have hmem := R.column_mem hz col
  refine ⟨(mem_Icc.mp hmem.1).1, ?_⟩
  have hcol := (dispersionProgression_mem _ _ _ _ _ _).mp hmem.2.2
  exact (Nat.zero_le _).trans_lt (mem_Ioc.mp hcol.1).1

theorem scaledRootPairLabelCoefficient_norm {k n H J : ℕ} {ι : Type*}
    (A : IntegerTemplate k) (U : ℕ) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (R : Region ι) {z : Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hlam : ∀ d, |lam d| ≤ 1) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : 0 < H) (hHJ : H ≤ J) (hJ : 2 ≤ J) :
    ‖scaledRootPairLabelCoefficient A U e lam f z d‖ ≤
      ∏ role, ((d role).divisors.card : ℝ) ^ J := by
  classical
  rw [scaledRootPairLabelCoefficient]
  split_ifs with hdiv
  · have hu : 0 < z.1 / A.primeSlopes (e (.inl 1)) := by
      have heq := Nat.mul_div_cancel' hdiv
      by_contra hh
      have hzero := Nat.eq_zero_of_not_pos hh
      rw [hzero, mul_zero] at heq
      exact (region_column_pos R hz false).1.ne' heq.symm
    apply rootPairLabelCoefficient_norm A U e lam f _ _ _ _ d
    · exact Nat.mul_pos hu (region_column_pos R hz false).2
    · exact Nat.mul_pos hu (region_column_pos R hz true).2
    · exact hlam
    · exact hf
    · exact hH
    · exact hHJ
    · exact hJ
  · rw [norm_zero]
    exact prod_nonneg (fun _ _ ↦ by positivity)

 def typeIILabelExponent : ℕ := 10 ^ 18 + 8

attribute [local irreducible] sieveDimension M26

def sieveTypeIILabelCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (z : Index) (d : LabelRole → ℕ) : ℂ :=
  scaledRootPairLabelCoefficient A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) f z d

theorem sieveTypeIILabelCoefficient_norm {n : ℕ} {ι : Type*} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (R : Region ι) {z : Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    ‖sieveTypeIILabelCoefficient A e N hN f z d‖ ≤
      ∏ role, ((d role).divisors.card : ℝ) ^ typeIILabelExponent :=
  scaledRootPairLabelCoefficient_norm A _ e _ f R hz d (abs_sieveMarkedCoefficients_le_one e N hN) hf
    (by norm_num) (by norm_num [typeIILabelExponent]) (by norm_num [typeIILabelExponent])

end

end Erdos287.PairPrimeMoment
