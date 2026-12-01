import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.RootSupport
import Erdos287.RootDistributionReduction.ModerateTypeI.PointBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem rootColumnCoefficient_split_aux_norm_sum_bound {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (s r m : ℕ) :
    (∑ aux ∈ retainedLabelCarrier lam.support, ‖rootColumnCoefficient A U e lam f s m 1 aux r‖) ≤
      retainedCRTPointTupleMass A U e lam (r * s) m * ‖squarefreeArithmeticFactor f r‖ := by
  simp only [rootColumnCoefficient, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ aux ∈ retainedLabelCarrier lam.support,
        (∑ p ∈ retainedCRTLabelFiber A U e lam.support (r * s) m aux, |lam p.1 * lam p.2|) *
          ‖squarefreeArithmeticFactor f r‖ := by
      apply sum_le_sum
      intro aux haux
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (norm_nonneg _)
    _ = _ := by rw [← sum_mul, retainedCRTLabel_abs_mass_eq_tupleMass]

theorem finite_triple_membership_sum_le (L R S D : Finset ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (∑ d ∈ L, ∑ r ∈ R, ∑ s ∈ S, if d ∈ D ∧ r ∈ D ∧ s ∈ D then W else 0) ≤
      (D.card : ℝ) ^ 3 * W := by
  classical
  let T := (L ×ˢ (R ×ˢ S)).filter (fun t ↦ t.1 ∈ D ∧ t.2.1 ∈ D ∧ t.2.2 ∈ D)
  have hT : T ⊆ D ×ˢ (D ×ˢ D) := by
    intro t ht
    have hh := (mem_filter.mp ht).2
    exact mem_product.mpr ⟨hh.1, mem_product.mpr hh.2⟩
  calc
    _ = ∑ _t ∈ T, W := by simp only [T, sum_filter, sum_product]
    _ = (T.card : ℝ) * W := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ ((D ×ˢ (D ×ˢ D)).card : ℝ) * W := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hT) hW
    _ = _ := by simp only [card_product, Nat.cast_mul]; ring

def wfCommonDivisorPointMass {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f g : ArithmeticFunction ℂ)
    (L R S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ d ∈ L, ∑ r ∈ R, ∑ s ∈ S, if d ∣ r ∧ d ∣ s then
    ‖squarefreeArithmeticFactor g s‖ *
      ∑ aux ∈ retainedLabelCarrier lam.support, ‖rootColumnCoefficient A U e lam f s m 1 aux r‖ else 0

theorem wfCommonDivisorPointMass_bound {k n H : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f g : ArithmeticFunction ℂ)
    (hlam : ∀ d, |lam d| ≤ 1)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ H)
    (L R S : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    wfCommonDivisorPointMass A U e lam f g L R S m ≤
      ((A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m)).divisors.card : ℝ) ^ (2 * H + 3) *
        ((retainedDivisorTupleBox A e (primeClassParameter A (e (.inl 0)) m)).card : ℝ) ^ 2 := by
  classical
  let M := A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m)
  let T := ((retainedDivisorTupleBox A e (primeClassParameter A (e (.inl 0)) m)).card : ℝ) ^ 2
  let W := (M.divisors.card : ℝ) ^ H
  have hM : 0 < M := (Nat.zero_le _).trans_lt (primeForm_gt_variable A _ _)
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hn (a : ArithmeticFunction ℂ) (ha : ∀ r, ‖a r‖ ≤ (r.divisors.card : ℝ) ^ H) (r : ℕ) (hr : r ∣ M) :
      ‖squarefreeArithmeticFactor a r‖ ≤ W := by
    apply ((squarefreeArithmeticFactor_norm a r).trans (ha r)).trans
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hM.ne' hr)
  have hpoint (d r s : ℕ) :
      (if d ∣ r ∧ d ∣ s then ‖squarefreeArithmeticFactor g s‖ *
        ∑ aux ∈ retainedLabelCarrier lam.support, ‖rootColumnCoefficient A U e lam f s m 1 aux r‖ else 0) ≤
      if d ∈ M.divisors ∧ r ∈ M.divisors ∧ s ∈ M.divisors then W * (T * W) else 0 := by
    have haux := rootColumnCoefficient_split_aux_norm_sum_bound A U e lam f s r m
    have htup := retainedCRTPointTupleMass_bound A U e lam hlam (r * s) m hm
    change retainedCRTPointTupleMass A U e lam (r * s) m ≤ if r * s ∣ M then T else 0 at htup
    by_cases hd : d ∣ r ∧ d ∣ s
    · rw [ite_eq_left hd]
      by_cases hrs : r * s ∣ M
      · have hr := (dvd_mul_right r s).trans hrs
        have hs := (dvd_mul_left s r).trans hrs
        have hD : d ∈ M.divisors ∧ r ∈ M.divisors ∧ s ∈ M.divisors :=
          ⟨Nat.mem_divisors.mpr ⟨hd.1.trans hr, hM.ne'⟩,
            Nat.mem_divisors.mpr ⟨hr, hM.ne'⟩, Nat.mem_divisors.mpr ⟨hs, hM.ne'⟩⟩
        rw [ite_eq_left hD]
        have htuple : retainedCRTPointTupleMass A U e lam (r * s) m ≤ T := by
          simpa only [ite_eq_left hrs] using htup
        exact mul_le_mul (hn g hg s hs)
          (haux.trans (mul_le_mul htuple (hn f hf r hr) (norm_nonneg _) (by dsimp [T]; positivity)))
          (sum_nonneg fun _ _ ↦ norm_nonneg _) (by dsimp [W]; positivity)
      · have hzero : retainedCRTPointTupleMass A U e lam (r * s) m ≤ 0 := by
          simpa only [ite_eq_right hrs] using htup
        have hz : (∑ aux ∈ retainedLabelCarrier lam.support, ‖rootColumnCoefficient A U e lam f s m 1 aux r‖) ≤ 0 :=
          haux.trans (mul_nonpos_of_nonpos_of_nonneg hzero (norm_nonneg _))
        exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hz).trans (by split_ifs <;> positivity)
    · rw [ite_eq_right hd]
      split_ifs <;> positivity
  calc
    _ ≤ ∑ d ∈ L, ∑ r ∈ R, ∑ s ∈ S,
        if d ∈ M.divisors ∧ r ∈ M.divisors ∧ s ∈ M.divisors then W * (T * W) else 0 :=
      sum_le_sum fun d hd ↦ sum_le_sum fun r hr ↦ sum_le_sum fun s hs ↦ hpoint d r s
    _ ≤ (M.divisors.card : ℝ) ^ 3 * (W * (T * W)) :=
      finite_triple_membership_sum_le L R S M.divisors (by dsimp [W, T]; positivity)
    _ = _ := by
      change (M.divisors.card : ℝ) ^ 3 * ((M.divisors.card : ℝ) ^ H * (T * (M.divisors.card : ℝ) ^ H)) =
        (M.divisors.card : ℝ) ^ (2 * H + 3) * T
      rw [show 2 * H + 3 = H + H + 3 by omega, pow_add, pow_add]
      ring

end

end Erdos287.PairPrimeMoment
