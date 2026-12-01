import Erdos287.RootDistributionReduction.ActualTypeIVeryLong

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem hb_right_plain_uniform_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (i : Fin sieveDimension) {B T : ℕ} (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (v : ℕ)
    (hv : 0 < v) (hvN : (v : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖(hbBoxRight U j box selection v : ℂ)‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  let a := Nat.log 2 v
  have hm : v ∈ Ico (2 ^ a) (2 ^ (a + 1)) :=
    mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hv.ne', Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v⟩
  have hh := hb_left_coefficient_uniform_M26 A hD hN i hB hTN hBT U j hj hj4 box hbox selectionᶜ a v hv hvN
  have he : dyadicArithmeticFactor (hbBoxLeft U j box selectionᶜ) a v = hbBoxRight U j box selection v :=
    ite_eq_left hm
  rwa [he] at hh

theorem hb_plain_short_l1_power_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N α : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hα : α ≤ 3)
    (i : Fin sieveDimension) {B T : ℕ} (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (V : Finset ℕ)
    (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ N ^ α) :
    (∑ v ∈ V, ‖(hbBoxRight U j box selection v : ℂ)‖) ≤ N ^ (α + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hpow : N ^ α ≤ N ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le hα
  have hpoint (v : ℕ) (hv : v ∈ V) := hb_right_plain_uniform_M26 A hD hN i hB hTN hBT U j hj hj4 box hbox
    selection v (hV v hv).1 ((hV v hv).2.trans hpow)
  have hcard := positive_nat_finset_card_le V (by positivity) hV
  calc
    _ ≤ ∑ _v ∈ V, N ^ (2 / (10 : ℝ) ^ 18) := sum_le_sum hpoint
    _ = (V.card : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ α * N ^ (2 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := (Real.rpow_add hN0 _ _).symm

theorem actualTypeIRow_l1_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T V : Finset ℕ) (β : ℕ → ℂ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hV : ∀ v ∈ V, 0 < v)
    {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (L R X Y : ℕ) (hL : 1 ≤ L) :
    ‖actualTypeIRow A e N hN f T V β σ block j box L R X Y‖ ≤
      N ^ (2 * sieveDelta + 27 / 50 + 2 / (10 : ℝ) ^ 18) *
        (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R)) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let Q := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support
  have hQC : (Q.card : ℝ) ≤ N ^ (2 * sieveDelta) :=
    actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN)
  have hTC : (T.card : ℝ) ≤ N ^ (27 / 50 : ℝ) := positive_nat_finset_card_le T (by positivity) hT
  have hlog : 0 ≤ 4 * (1 + Real.log R) := by have hh := Real.log_natCast_nonneg R; linarith
  have hp (aux : ℕ) (_haux : aux ∈ Q) (r : ℕ) (hr : r ∈ T) :
      ‖actualTypeILabelRow A e N hN f 1 aux r V β σ block j box L R X Y‖ ≤
        N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R)) := by
    apply actualTypeILabelRow_bound_M26 A e hN f hf 1 aux r (hT r hr).1 _ V β hV hj box hI L R X Y hL
    exact (hT r hr).2.trans ((Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (27 / 50 : ℝ) ≤ 3)).trans_eq (Real.rpow_natCast N 3))
  change ‖∑ aux ∈ Q, ∑ r ∈ T, actualTypeILabelRow A e N hN f 1 aux r V β σ block j box L R X Y‖ ≤ _
  apply (finite_double_uniform_norm Q T _ (by positivity) hp).trans
  calc
    _ ≤ N ^ (2 * sieveDelta) * N ^ (27 / 50 : ℝ) *
        (N ^ (2 / (10 : ℝ) ^ 18) * (∑ v ∈ V, ‖β v‖) * (4 * (1 + Real.log R))) := by gcongr
    _ = _ := by
      rw [show N ^ (2 * sieveDelta + 27 / 50 + 2 / (10 : ℝ) ^ 18) =
        (N ^ (2 * sieveDelta) * N ^ (27 / 50 : ℝ)) * N ^ (2 / (10 : ℝ) ^ 18) by
          rw [Real.rpow_add hN0, Real.rpow_add hN0]]
      ring

theorem actualTypeIRow_plain_veryLong_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (T V : Finset ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hV : ∀ v ∈ V, 0 < v)
    {B T₀ : ℕ} (hB : 0 < B) (hT₀N : (T₀ : ℝ) ≤ 10 * N)
    (hBT : B ≤ A.primeForm (e (.inl 0)) T₀) {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (hI : hbBoxTypeI σ block j box) (hVeryLong : hbBoxVeryLong N σ block j box)
    (L R X Y : ℕ) (hL : 1 ≤ L)
    (hR : (R : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖actualTypeIRow A e N hN f T V
      (fun v ↦ (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
        σ block j box L R X Y‖ ≤ N ^ (97 / 100 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  let V' := activeTypeIShorts V (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)) L R X Y
  have hV' := activeTypeIShorts_veryLong_bounds hN0 (one_lt_of_M26_quarter_le hN).le V _ L R X Y hV
    (fun u hu ↦ hbBoxVeryLong_support box hVeryLong hu) hY
  have hβ := hb_plain_short_l1_power_M26 A hD hN (by norm_num : (41 / 100 : ℝ) ≤ 3) (e (.inl 0))
    hB hT₀N hBT (dyadicHBCutoff block) j hj hj4 box hbox (hbBoxOuterSelection σ block j box) V' hV'
  have hlog := typeI_log_interval_budget_M26 hN R hR
  rw [actualTypeIRow_active_short A e N hN f T V _ σ block j box L R X Y]
  apply (actualTypeIRow_l1_bound_M26 A e hN f hf T V' _ hT (fun v hv ↦ (hV' v hv).1) hj box hI L R X Y hL).trans
  calc
    _ ≤ N ^ (2 * sieveDelta + 27 / 50 + 2 / (10 : ℝ) ^ 18) *
        N ^ (41 / 100 + 2 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := by
      have hlog0 : 0 ≤ 4 * (1 + Real.log R) := by have hh := Real.log_natCast_nonneg R; linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity)) hlog hlog0 (by positivity)
    _ = N ^ (2 * sieveDelta + 95 / 100 + 5 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num [sieveDelta])

end

end Erdos287.PairPrimeMoment
