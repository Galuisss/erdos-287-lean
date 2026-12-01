import Erdos287.RootDistributionReduction.TypeIRowBound
import Erdos287.RootDistributionReduction.TinyReferenceBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem finite_double_uniform_norm {α β : Type*} (S : Finset α) (T : Finset β)
    (F : α → β → ℂ) {C : ℝ} (hC : 0 ≤ C) (hF : ∀ a ∈ S, ∀ b ∈ T, ‖F a b‖ ≤ C) :
    ‖∑ a ∈ S, ∑ b ∈ T, F a b‖ ≤ (S.card : ℝ) * (T.card : ℝ) * C := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a ∈ S, (T.card : ℝ) * C := by
      apply sum_le_sum
      intro a ha
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _b ∈ T, C := sum_le_sum (fun b hb ↦ hF a ha b hb)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

attribute [local irreducible] sieveDimension M26

def actualTypeILabelRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux r then
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * short))
    letI : NeZero q := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    hbTypeIRootRow (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A _ e (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1)
      q (fun a ↦ canonicalPrimeResidue A _ e aux (r * short) a h.2.1 h.2.2.2.2.1)
      V β σ block j box L R X Y
  else 0

theorem actualTypeILabelRow_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    (V : Finset ℕ) (β : ℕ → ℂ) (hV : ∀ v ∈ V, 0 < v) {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (L R X Y : ℕ) (hL : 1 ≤ L) :
    ‖actualTypeILabelRow A e N hN f short aux r V β σ block j box L R X Y‖ ≤
      N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R)) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  by_cases h : actualPoissonLabelGood A e N short aux r
  · unfold actualTypeILabelRow
    rw [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    apply (hbTypeIRootRow_bound _ _ _ _
      (fun a ha ↦ canonicalPrimeResidue_coprime A _ e aux (r * short) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha)
      V β hV hj box hI L R X Y hL).trans
    have hmass := actual_retainedRootWFWeight_l1_M26 A _ e hN f hf aux r h.1 h.2.1 h.2.2.1 hr hrN
    have hlog : 0 ≤ 4 * (1 + Real.log R) := by have hh := Real.log_natCast_nonneg R; linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmass
      (sum_nonneg (fun _ _ ↦ norm_nonneg _))) hlog
  · simp only [actualTypeILabelRow, dite_eq_right h, norm_zero]
    have hlog : 0 ≤ 4 * (1 + Real.log R) := by have hh := Real.log_natCast_nonneg R; linarith
    positivity

def actualTypeIRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T : Finset ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ :=
  ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
    ∑ r ∈ T, actualTypeILabelRow A e N hN f 1 aux r V β σ block j box L R X Y

theorem typeI_log_interval_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R : ℕ) (hR : (R : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    4 * (1 + Real.log R) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := one_le_log_of_M26_quarter_le hN
  have hl : Real.log R ≤ 2 * Real.log N := by
    by_cases hz : R = 0
    · simp only [hz, Nat.cast_zero, Real.log_zero]
      linarith only [hv]
    · have hh := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) hR
      rw [Real.log_rpow hN0] at hh
      nlinarith only [hh, hv]
  apply (show 4 * (1 + Real.log R) ≤ (100 * Real.log N) ^ (1 : ℕ) by
    simp only [pow_one]; linarith only [hl, hv]).trans
  exact regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20)

/-- All genuine retained λ roots and all WF labels of level N^.54 are
paid uniformly when the complementary product is at most N^.41. -/
theorem actualTypeIRow_veryLong_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (T V : Finset ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ N ^ (41 / 100 : ℝ))
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm (e (.inl 0)) T₀) {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (hI : hbBoxTypeI σ block j box) (a L R X Y : ℕ) (hL : 1 ≤ L)
    (hR : (R : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖actualTypeIRow A e N hN f T V
      (fun v ↦ (dyadicArithmeticFactor (hbBoxRight (dyadicHBCutoff block) j box
        (hbBoxOuterSelection σ block j box)) a v : ℂ)) σ block j box L R X Y‖ ≤ N ^ (97 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let Q := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support
  let β := fun v ↦ (dyadicArithmeticFactor (hbBoxRight (dyadicHBCutoff block) j box
    (hbBoxOuterSelection σ block j box)) a v : ℂ)
  have hβ : (∑ v ∈ V, ‖β v‖) ≤ N ^ (41 / 100 + 2 / (10 : ℝ) ^ 18) :=
    hb_short_l1_power_M26 A e hD hN (by norm_num : (41 / 100 : ℝ) ≤ 3) hB hT₀N hBT
      (dyadicHBCutoff block) j hj hj4 box hbox (hbBoxOuterSelection σ block j box) a V hV
  have hlog := typeI_log_interval_budget_M26 hN R hR
  have hQC : (Q.card : ℝ) ≤ N ^ (2 * sieveDelta) :=
    actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN)
  have hTC : (T.card : ℝ) ≤ N ^ (27 / 50 : ℝ) := positive_nat_finset_card_le T (by positivity) hT
  have hpoint (aux : ℕ) (_haux : aux ∈ Q) (r : ℕ) (hr : r ∈ T) :
      ‖actualTypeILabelRow A e N hN f 1 aux r V β σ block j box L R X Y‖ ≤
        N ^ (41 / 100 + 5 / (10 : ℝ) ^ 18) := by
    have hrN : (r : ℝ) ≤ N ^ (3 : ℕ) := by
      apply (hT r hr).2.trans
      rw [← Real.rpow_natCast N 3]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    apply (actualTypeILabelRow_bound_M26 A e hN f hf 1 aux r (hT r hr).1 hrN V β
      (fun v hv ↦ (hV v hv).1) hj box hI L R X Y hL).trans
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * N ^ (41 / 100 + 2 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by
        have hlog0 : 0 ≤ 4 * (1 + Real.log R) := by have hh := Real.log_natCast_nonneg R; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity)) hlog hlog0 (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  change ‖∑ aux ∈ Q, ∑ r ∈ T, actualTypeILabelRow A e N hN f 1 aux r V β σ block j box L R X Y‖ ≤ _
  apply (finite_double_uniform_norm Q T _ (by positivity) hpoint).trans
  calc
    _ ≤ N ^ (2 * sieveDelta) * N ^ (27 / 50 : ℝ) * N ^ (41 / 100 + 5 / (10 : ℝ) ^ 18) := by gcongr
    _ = N ^ (2 * sieveDelta + 27 / 50 + 41 / 100 + 5 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta])

end

end Erdos287.PairPrimeMoment
