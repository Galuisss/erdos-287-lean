import Erdos287.ClassicalDI.Dispersion.GammaDyadic
import Erdos287.ClassicalDI.Payment.Exponents
import Erdos287.ClassicalDI.Threshold.ErrorPowers

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem retainedLabelCarrier_actual_bounds {n : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) {aux : ℕ}
    (haux : aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support) :
    0 < aux ∧ (aux : ℝ) ≤ N ^ (2 * δ) := by
  refine ⟨retainedLabelCarrier_pos _ (fun d hd => (SieveModel.markedCoefficients_support e hN hd).1) haux, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
  have hh := mem_product.mp hp
  exact retained_merged_label_bound e hN hh.1 hh.2

theorem largeGammaCarrier_bounds {N : ℝ} (hN : 0 < N) {q : ℕ} (hq : q ∈ largeGammaCarrier N) :
    0 < q ∧ (q : ℝ) ≤ N ^ (bs + 4 * δ ^ 2) := by
  have hc := mem_Icc.mp (mem_filter.mp hq).1
  exact ⟨hc.1, (by exact_mod_cast hc.2 : (q : ℝ) ≤ ⌊N ^ (bs + 4 * δ ^ 2)⌋₊).trans
    (Nat.floor_le (Real.rpow_nonneg hN.le _))⟩

theorem hbBoxGroupingError_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {j : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) (U : ℕ) :
    boxGroupingError x (HeathBrown.factors U j).length ≤ Payment.dyadicSlack := by
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  have hl : (90000000000 : ℝ) ≤ Real.log x :=
    ((by norm_num : (90000000000 : ℝ) ≤ 2 ^ (40 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 40 ≤ 1000))).trans
        (Threshold.log_ge_two_pow_thousand hx)
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (hbBoxGroupingError_le_nine hx1 hj hj4 U).trans
  unfold HeathBrown.dyadicError Payment.dyadicSlack
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.log_pos hx1)).mpr
  norm_num
  nlinarith only [hl, hlog2]

/-- Every genuine active HB box has the exact new Type I/II length alternative. -/
theorem hb_active_box_oriented_lengths_M0 {s : Finset ℕ} {block j u v : ℕ} {θ ξ : ℝ}
    (h : Block θ ξ) (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes s block j)
    (hu : hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection (σ θ ξ) block j box) u ≠ 0)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection (σ θ ξ) block j box) v ≠ 0) :
    (∃ i, hbBoxOuterSelection (σ θ ξ) block j box = {i} ∧ j ≤ i.val ∧
      (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^ (σ θ ξ) ≤ u) ∨
      ∃ ν : ℝ, 1 - 3 * σ θ ξ - Payment.dyadicSlack ≤ ν ∧
        ν ≤ 1 / 4 + Payment.dyadicSlack ∧
        (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^ ν ≤ v ∧
        (v : ℝ) ≤ 256 * (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^ ν := by
  have hh := hb_active_box_oriented_lengths (groupable h).1.le hj hj4 hbox hu hv
  have he := hbBoxGroupingError_M0 hx hj hj4 (dyadicHBCutoff block)
  rcases hh with hi | ⟨ν, hlo, hhi, hvlo, hvhi⟩
  · exact Or.inl hi
  · exact Or.inr ⟨ν, (sub_le_sub_left he (1 - 3 * σ θ ξ)).trans hlo,
      hhi.trans (add_le_add (le_refl (1 / 4 : ℝ)) he), hvlo, hvhi⟩

/-- The combined-modulus BV complement lies in the certified classical exponent region. -/
theorem spectralBlock_of_not_bv {N x modulus θ ξ : ℝ}
    (hN : 1 ≤ N) (hx : 1 < x) (hscale : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18))
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * δ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ b)
    (hmod : modulus ≤ x ^ (θ + ξ + 2 / (10 : ℝ) ^ 18))
    (hlarge : N ^ (1 / 2 - τ / 4) < modulus) : Block θ ξ := by
  refine ⟨hθ0, hθ1, ?_, hξ1⟩
  by_contra hn
  have hlower : ξ < 1 / 2 - θ - τ := lt_of_not_ge hn
  have hexp0 : 0 ≤ θ + ξ + 2 / (10 : ℝ) ^ 18 := by positivity
  have hh := Real.rpow_le_rpow (by linarith : 0 ≤ x) hscale hexp0
  rw [← Real.rpow_mul (zero_le_one.trans hN)] at hh
  have hexp : (1 + 2 / (10 : ℝ) ^ 18) * (θ + ξ + 2 / (10 : ℝ) ^ 18) ≤ 1 / 2 - τ / 4 := by
    norm_num [τ] at hlower ⊢
    linarith
  exact (not_lt_of_ge (hmod.trans (hh.trans (Real.rpow_le_rpow_of_exponent_le hN hexp)))) hlarge


theorem hundred_le_omega_power {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (100 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hp := regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (J := 1) (by norm_num)
  simp only [pow_one] at hp
  exact (by linarith : (100 : ℝ) ≤ 100 * Real.log N).trans hp

theorem primeDyadicUpper_bounds_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L R t block : ℕ}
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (hb : block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t)) :
    N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ∧
      (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  obtain ⟨m, hm, hi⟩ := mem_image.mp hb
  have hm0 : 0 < m := by have hh := (mem_Ioc.mp hm).1; omega
  have hmSlice : m ∈ dyadicSlice (Ioc (A.primeForm (e (.inl 0)) L) t) block := mem_filter.mpr ⟨hm, hi⟩
  have hbounds := dyadicSlice_positive_bounds _ hmSlice hm0
  have hxlo : N ≤ (m : ℝ) := hNL.trans (by exact_mod_cast
    ((primeForm_gt_variable A (e (.inl 0)) L).le.trans (mem_Ioc.mp hm).1.le))
  have hmhi : (m : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
    (show (m : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast (mem_Ioc.mp hm).2.trans htt).trans
      (primeForm_endpoint_bounds A hD hN _ hRN)
  have hxhi : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ 2 * (m : ℝ) := by
    unfold Erdos287.FactorableUpper.dyadicUpper
    rw [pow_succ]
    exact_mod_cast (by nlinarith only [hbounds.1] : 2 ^ block * 2 ≤ 2 * m)
  have h2 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_omega_power hN)
  refine ⟨hxlo.trans (by exact_mod_cast hbounds.2.le), ?_⟩
  calc
    _ ≤ 2 * N ^ (1 + 1 / (10 : ℝ) ^ 18) := hxhi.trans (mul_le_mul_of_nonneg_left hmhi (by norm_num))
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

def gammaDyadicPairCarrier {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) : Finset (ℕ × ℕ) :=
  dyadicSlice (largeGammaCarrier N) mainBlock ×ˢ
    dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock

theorem gammaDyadicPair_exponent_bounds {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    {auxBlock mainBlock : ℕ} {p : ℕ × ℕ} (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock) :
    0 ≤ dyadicLabelExponent x auxBlock ∧ dyadicLabelExponent x auxBlock ≤ 2 * δ ∧
      0 ≤ dyadicLabelExponent x mainBlock ∧ dyadicLabelExponent x mainBlock ≤ b := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  obtain ⟨hq, haux⟩ := mem_product.mp hp
  have hqb := largeGammaCarrier_bounds hN0 (mem_filter.mp hq).1
  have hab := retainedLabelCarrier_actual_bounds e
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (mem_filter.mp haux).1
  have hξ := dyadicLabelExponent_le hN0.le hx hNx (by positivity : 0 ≤ bs + 4 * δ ^ 2) _ hq hqb.1 hqb.2
  refine ⟨dyadicLabelExponent_nonneg hx _,
    dyadicLabelExponent_le hN0.le hx hNx (by norm_num [δ]) _ haux hab.1 hab.2,
    dyadicLabelExponent_nonneg hx _, hξ.trans ?_⟩
  norm_num [bs, b, δ]

end
end Erdos287.ClassicalDI.Dispersion
