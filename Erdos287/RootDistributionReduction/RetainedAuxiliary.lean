import Erdos287.RootDistributionReduction.FixedScale
import Erdos287.RootDistributionReduction.RhoFusion

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients MaynardSieve

theorem extendDivisor_positive {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (d : Fin n → ℕ) (hd : ∀ j, 0 < d j) : ∀ i, 0 < extendDivisor e d i := by
  intro i
  obtain ⟨a, rfl⟩ := e.surjective i
  rcases a with a | a
  · simp only [extendDivisor_marked]; omega
  · simpa only [extendDivisor_retained] using hd a

theorem extendDivisor_lcm_root_iff {k m n : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (d f : Fin n → ℕ) (r : ℕ) :
    (∀ i, Nat.lcm (extendDivisor e d i) (extendDivisor e f i) ∣ A.primeForm i r) ↔
      ∀ j, Nat.lcm (d j) (f j) ∣ A.primeForm (e (.inr j)) r := by
  constructor
  · intro h j
    simpa only [extendDivisor_retained] using h (e (.inr j))
  · intro h i
    obtain ⟨a, rfl⟩ := e.surjective i
    rcases a with a | a
    · simp only [extendDivisor_marked, Nat.lcm_self, one_dvd]
    · simpa only [extendDivisor_retained] using h a

theorem retained_pairSum_eq_full {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (T : Finset ℕ) (P : ℕ → Prop) (g : ℕ → ℝ) (d f : Fin n → ℕ) :
    pairSum (fun j ↦ A.primeSlopes (e (.inr j))) T P g d f =
      pairSum A.primeSlopes T P g (extendDivisor e d) (extendDivisor e f) := by
  classical
  unfold pairSum
  apply Finset.sum_congr rfl
  intro r hr
  simp only [IntegerTemplate.affineForm_primeSlopes, extendDivisor_lcm_root_iff]
  rfl

/-- Removing the ρ coordinate leaves exactly the original retained BFM tuple
pairs; their full-coordinate lifts have both marked divisors equal to one. -/
theorem retained_square_sum_eq_full_pairs {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ)
    (T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ) :
    (∑ r ∈ T, if P r then (retainedDivisorSum A e lam r) ^ 2 * g r else 0) =
      ∑ d ∈ lam.support, ∑ f ∈ lam.support, lam d * lam f *
        pairSum A.primeSlopes T P g (extendDivisor e d) (extendDivisor e f) := by
  classical
  have hsum : ∀ r, retainedDivisorSum A e lam r = divisorSum (fun j ↦ A.primeSlopes (e (.inr j))) lam r := by
    intro r
    unfold retainedDivisorSum divisorSum
    simp only [affineForm, IntegerTemplate.primeForm, IntegerTemplate.primeSlopes]
    rfl
  simp_rw [← retained_pairSum_eq_full]
  rw [← sum_squareWeight]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hp : P r <;> simp only [hp, ite_true, ite_false, MaynardSieve.squareWeight, ← hsum, mul_comm]

attribute [local irreducible] sieveDimension M26

/-- The retained auxiliary modulus has ideal level N^(2δ), with all fixed
template and pre-sieve factors covered by the established N^(1e-18) dilation. -/
theorem retained_primeModulus_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension)
    {d f : Fin n → ℕ}
    (hd : d ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (hf : f ∈ (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) :
    (primeModulus A (preSieveCutoff sieveDimension) i (extendDivisor e d) (extendDivisor e f) : ℝ) ≤
      N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 * sieveDelta) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le hN
  obtain ⟨hdpos, hdprod⟩ := sieveMarkedCoefficients_support e hN1 hd
  obtain ⟨hfpos, hfprod⟩ := sieveMarkedCoefficients_support e hN1 hf
  have hprod := lcm_product_le_support_product (extendDivisor e d) (extendDivisor e f)
    (extendDivisor_positive e d hdpos) (extendDivisor_positive e f hfpos)
  have hprodR : (∏ a, (Nat.lcm (extendDivisor e d a) (extendDivisor e f a) : ℝ)) ≤ N ^ (2 * sieveDelta) := by
    have hp : ((∏ a, Nat.lcm (extendDivisor e d a) (extendDivisor e f a) : ℕ) : ℝ) ≤
        ((∏ a, extendDivisor e d a : ℕ) : ℝ) * ((∏ a, extendDivisor e f a : ℕ) : ℝ) := by exact_mod_cast hprod
    rw [extendDivisor_prod, extendDivisor_prod] at hp
    calc
      _ ≤ ((∏ a, d a : ℕ) : ℝ) * ((∏ a, f a : ℕ) : ℝ) := by simpa only [Nat.cast_prod] using hp
      _ ≤ N ^ sieveDelta * N ^ sieveDelta := mul_le_mul hdprod hfprod (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by exact_mod_cast preSieveModulus_pos _ _
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hiD : (A.primeSlopes i : ℝ) ≤ A.modulus := by exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hDW : (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (fixed_scale_tiny_M26 A hD hN)
    calc
      _ = 1 * (A.modulus : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * 1 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  unfold primeModulus divisorModulus
  simp only [Nat.cast_mul, Nat.cast_prod]
  rw [← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hiD (by positivity)).trans hDW) hprodR (by positivity) (by positivity)

end

end Erdos287.PairPrimeMoment
