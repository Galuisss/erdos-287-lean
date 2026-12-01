import Erdos287.ClassicalDI.TypeI.Smoothing.HBGeometry

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

def jointHBProfile {block j : ℕ}
    (N : ℝ) (hN : 1 < N) (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y v : ℕ) : 𝓢(ℝ, ℂ) :=
  typeIJointSchwartz DICutoff.order
    (typeILongWidth_pos (zero_lt_one.trans hN) (M := 2 ^ box i) (Nat.two_pow_pos _)) (typeILongWidth N Y)
    j i.val (2 ^ box i - 1) (2 * 2 ^ box i - 1) (by omega)
    (hbWindowLower X block) (hbWindowUpper Y block) v

def actualJointHBPrincipal {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) (H : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 (Y / 2 ^ box i),
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
      ∑ p ∈ P, actualFirstPrincipal A e N hN f (jointHBProfile N hN box i hM X Y v) H 1 p.2 p.1 v

def actualJointHBRamanujan {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) (H : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 (Y / 2 ^ box i),
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
      ∑ p ∈ P, actualFirstRamanujan A e N hN f (jointHBProfile N hN box i hM X Y v) H 1 p.2 p.1 v

def actualJointHBTail {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) (H : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 (Y / 2 ^ box i),
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
      ∑ p ∈ P, actualFirstSchwartzTail A e N hN f (jointHBProfile N hN box i hM X Y v) H 1 p.2 p.1 v

theorem actualTypeIJointHBPoisson_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) (H : ℝ) :
    actualTypeIJointHBPoisson A e N hN f P σ block j box i hM DICutoff.order X Y =
      actualJointHBPrincipal A e N hN f P σ block j box i hM X Y H -
        actualJointHBRamanujan A e N hN f P σ block j box i hM X Y H +
          actualJointHBTail A e N hN f P σ block j box i hM X Y H := by
  have hpow : (2 : ℕ) ^ (box i + 1) = 2 * 2 ^ box i := by rw [pow_succ]; ring
  have hsource (ψ : 𝓢(ℝ, ℂ)) (q aux v : ℕ) :
      actualUnitLabelSchwartzPoisson A e N hN f ψ q aux v =
        actualFirstSchwartzPoisson A e N hN f ψ 1 aux q v := rfl
  unfold actualTypeIJointHBPoisson actualJointHBPrincipal actualJointHBRamanujan actualJointHBTail
  simp only [hpow, hsource]
  change (∑ v ∈ Icc 1 (Y / 2 ^ box i),
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
      ∑ p ∈ P, actualFirstSchwartzPoisson A e N hN f (jointHBProfile N hN box i hM X Y v) 1 p.2 p.1 v) = _
  simp_rw [actualFirstSchwartzPoisson_split A e N hN f _ H]
  simp only [sum_add_distrib, sum_sub_distrib, mul_add, mul_sub]

theorem weighted_pair_norm_bound {α β : Type*} (V : Finset α) (P : Finset β)
    (b : α → ℂ) (F : α → β → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hF : ∀ v ∈ V, ∀ p ∈ P, ‖F v p‖ ≤ E) :
    ‖∑ v ∈ V, b v * ∑ p ∈ P, F v p‖ ≤ (∑ v ∈ V, ‖b v‖) * (P.card : ℝ) * E := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v ∈ V, ‖b v‖ * ((P.card : ℝ) * E) := by
      apply sum_le_sum
      intro v hv
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sum_le _ _).trans ((sum_le_sum (hF v hv)).trans_eq (by rw [sum_const, nsmul_eq_mul]))
    _ = _ := by rw [← sum_mul]; ring

theorem actualJointHBTail_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) (hY : 0 < Y) (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hQ : ∀ p ∈ P, (firstLabelModulus A e 1 p.2 p.1 : ℝ) ≤ N ^ (3 : ℕ))
    (hH : ∀ p ∈ P, typeIPowerHeight N ((2 ^ box i : ℕ) : ℝ) (firstLabelModulus A e 1 p.2 p.1) ≤ H) :
    ‖actualJointHBTail A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      f P σ block j box i hM X Y H‖ ≤ N ^ (-92 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hR := hb_endpoint_cap_M0 hN hB hBN _ j box hbox i
  have hcard := pairCarrier_card_le_square_M0 e hN T hT P hP
  have hβ := hb_short_interval_l1_square_M0 hN (show 0 < 2 ^ box i by positivity)
    hB hBN hYN _ j hj hj4 box hbox (hbBoxOuterSelection σ block j box)
  unfold actualJointHBTail
  apply (weighted_pair_norm_bound _ P _ _ (by positivity : 0 ≤ N ^ (-96 : ℝ)) ?_).trans
  · calc
      _ ≤ N ^ (2 : ℕ) * N ^ (2 : ℕ) * N ^ (-96 : ℝ) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        norm_num
  · intro v hv p hp
    have hq := hT p.1 (mem_product.mp (hP hp)).1
    have hq3 := hq.2.trans (le_self_pow₀ hN1 (by decide : (3 : ℕ) ≠ 0))
    have hMv : 2 ^ box i * v ≤ Y := by
      have hh := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ box i)).mp (mem_Icc.mp hv).2
      simpa only [Nat.mul_comm] using hh
    exact actualFirstSchwartzTail_joint_M0 A e hN (2 ^ box i) Y hM hY j i.val
      (hbWindowLower X block) (hbWindowUpper Y block) Y v hR (min_le_left _ _)
      (mem_Icc.mp hv).1 hMv
      f hf 1 p.2 p.1 hq.1 hq3 (hQ p hp) (hH p hp)

theorem actualJointHBRamanujan_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (hscale : N ^ (1 / 4 : ℝ) ≤ ((2 ^ box i : ℕ) : ℝ))
    (X Y : ℕ) (hY : 0 < Y) (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hQ : ∀ p ∈ P, (firstLabelModulus A e 1 p.2 p.1 : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖actualJointHBRamanujan A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      f P σ block j box i hM X Y H‖ ≤ N ^ (4 / 5 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hR := hb_endpoint_cap_M0 hN hB hBN _ j box hbox i
  have hβ := hb_short_interval_l1_M0 (M := 2 ^ box i) hN hB hBN hYN _ j hj hj4 box hbox
    (hbBoxOuterSelection σ block j box)
  have hratio : (Y : ℝ) / (2 ^ box i : ℕ) ≤ N ^ (3 / 4 + 1 / (10 : ℝ) ^ 18) := by
    calc
      _ ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) / N ^ (1 / 4 : ℝ) :=
        div_le_div₀ (by positivity) hYN (Real.rpow_pos_of_pos hN0 _) hscale
      _ = _ := by rw [← Real.rpow_sub hN0]; congr 1; ring
  unfold actualJointHBRamanujan
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v ∈ Icc 1 (Y / 2 ^ box i),
        ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)‖ *
          N ^ (30 * typeISmoothingExponent + 23 * DITail.omega) := by
      apply sum_le_sum
      intro v hv
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hMv : 2 ^ box i * v ≤ Y := by
        have hh := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ box i)).mp (mem_Icc.mp hv).2
        simpa only [Nat.mul_comm] using hh
      exact actualFirstRamanujan_joint_pair_sum_M0 A e hN (2 ^ box i) Y hM hY j i.val hR
        (hbWindowLower X block) (hbWindowUpper Y block) v hMv f hf T hT P hP hQ
    _ = (∑ v ∈ Icc 1 (Y / 2 ^ box i),
        ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)‖) *
          N ^ (30 * typeISmoothingExponent + 23 * DITail.omega) := (sum_mul _ _ _).symm
    _ ≤ (((Y : ℝ) / (2 ^ box i : ℕ)) * N ^ (2 / (10 : ℝ) ^ 18)) *
        N ^ (30 * typeISmoothingExponent + 23 * DITail.omega) :=
      mul_le_mul_of_nonneg_right hβ (by positivity)
    _ ≤ (N ^ (3 / 4 + 1 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18)) *
        N ^ (30 * typeISmoothingExponent + 23 * DITail.omega) := by gcongr
    _ = N ^ (3 / 4 + 30 * typeISmoothingExponent + 26 * DITail.omega) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      norm_num [DITail.omega]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent, DITail.omega])

end
end Erdos287.ClassicalDI.TypeI
