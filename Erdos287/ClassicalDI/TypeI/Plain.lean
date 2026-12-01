import Erdos287.ClassicalDI.TypeI.Row
import Erdos287.ClassicalDI.Dispersion.TemplateScale

namespace Erdos287.ClassicalDI.TypeI

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem retainedLabelCarrier_bounds {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) {aux : ℕ}
    (ha : aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) :
    0 < aux ∧ (aux : ℝ) ≤ N ^ (2 * δ) := by
  refine ⟨retainedLabelCarrier_pos _
    (fun d hd => (SieveModel.markedCoefficients_support e hN hd).1) ha, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  have hh := mem_product.mp hp
  exact Dispersion.retained_merged_label_bound e hN hh.1 hh.2

theorem retainedLabelCarrier_card_le {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) :
    ((retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support).card : ℝ) ≤
      N ^ (2 * δ) := by
  apply positive_nat_finset_card_le _ (by positivity)
  intro aux haux
  refine ⟨retainedLabelCarrier_pos _
    (fun d hd => (SieveModel.markedCoefficients_support e hN hd).1) haux, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
  have hh := mem_product.mp hp
  exact Dispersion.retained_merged_label_bound e hN hh.1 hh.2

theorem actualTypeILabelRow_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    (V : Finset ℕ) (β : ℕ → ℂ) (hV : ∀ v ∈ V, 0 < v)
    {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (L R X Y : ℕ) (hL : 1 ≤ L) :
    ‖actualTypeILabelRow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      f short aux r V β σ block j box L R X Y‖ ≤
      N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R)) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hlog : 0 ≤ 4 * (1 + Real.log R) := by
    have hh := Real.log_natCast_nonneg R
    linarith
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · unfold actualTypeILabelRow
    rw [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus preCutoff A.modulus * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    apply (hbTypeIRootRow_bound _ _ _ _
      (fun a ha => canonicalPrimeResidue_coprime A preCutoff e aux (r * short) a
        h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha) V β hV hj box hI L R X Y hL).trans
    have hmass := Dispersion.retainedRootWFWeight_l1_bound A preCutoff e hN f hf
      aux r h.1 h.2.1 h.2.2.1 hr hrN
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmass (sum_nonneg (fun _ _ => norm_nonneg _))) hlog
  · simp only [actualTypeILabelRow, dite_eq_right h, norm_zero]
    positivity

theorem actualTypeIShortRow_l1_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N α : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hα : α ≤ 3) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short : ℕ) (T V : Finset ℕ) (β : ℕ → ℂ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ α) (hV : ∀ v ∈ V, 0 < v)
    {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (L R X Y : ℕ) (hL : 1 ≤ L) :
    ‖actualTypeIShortRow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      f short T V β σ block j box L R X Y‖ ≤
      N ^ (2 * δ + α + 2 / (10 : ℝ) ^ 18) *
        (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R)) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let Q := retainedLabelCarrier
    (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support
  have hQC : (Q.card : ℝ) ≤ N ^ (2 * δ) := retainedLabelCarrier_card_le e _
  have hTC : (T.card : ℝ) ≤ N ^ α := positive_nat_finset_card_le T (by positivity) hT
  have hlog : 0 ≤ 4 * (1 + Real.log R) := by
    have hh := Real.log_natCast_nonneg R
    linarith
  have hp (aux : ℕ) (_haux : aux ∈ Q) (r : ℕ) (hr : r ∈ T) :
      ‖actualTypeILabelRow A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f short aux r V β σ block j box L R X Y‖ ≤
      N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R)) := by
    apply actualTypeILabelRow_bound_M0 A e hN f hf short aux r (hT r hr).1 _
      V β hV hj box hI L R X Y hL
    exact (hT r hr).2.trans ((Real.rpow_le_rpow_of_exponent_le hN1 hα).trans_eq
      (Real.rpow_natCast N 3))
  unfold actualTypeIShortRow
  apply (finite_double_uniform_norm Q T _ (by positivity) hp).trans
  calc
    _ ≤ N ^ (2 * δ) * N ^ α *
        (N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R))) := by
      gcongr
    _ = _ := by rw [Real.rpow_add hN0, Real.rpow_add hN0]; ring

theorem typeI_log_interval_budget_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R : ℕ) (hR : (R : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    4 * (1 + Real.log R) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
  typeI_log_interval_budget_M26 (Threshold.legacy_quarter_le hN) R hR

end
end Erdos287.ClassicalDI.TypeI
