import Erdos287.ClassicalDI.TypeI.Smoothing.PrefixRamanujan

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem prefixRamanujan_joint_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (hscale : N ^ (1 / 4 : ℝ) ≤ ((2 ^ box i : ℕ) : ℝ))
    (X Y : ℕ) (hY : 0 < Y) (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (H : FirstLabel → ℝ)
    (hQ : ∀ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖prefixRamanujan A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S K D
      (Icc 1 (Y / 2 ^ box i))
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (jointHBProfile N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) box i hM X Y) H‖ ≤ N ^ (4 / 5 : ℝ) := by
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
  unfold prefixRamanujan actualFirstRamanujanSum
  have he : (∑ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      firstPrefixWeight g K D l * ∑ v ∈ Icc 1 (Y / 2 ^ box i),
        (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
          actualFirstRamanujan A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f
            (jointHBProfile N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) box i hM X Y v)
            (H l) l.1 l.2.1 l.2.2 v) =
      ∑ v ∈ Icc 1 (Y / 2 ^ box i),
        (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
          ∑ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
            firstPrefixWeight g K D l * actualFirstRamanujan A e N
              (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f
              (jointHBProfile N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) box i hM X Y v)
              (H l) l.1 l.2.1 l.2.2 v := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro l hl
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v ∈ Icc 1 (Y / 2 ^ box i),
        ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)‖ *
          N ^ (30 * typeISmoothingExponent + 28 * DITail.omega) := by
      apply sum_le_sum
      intro v hv
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hMv : 2 ^ box i * v ≤ Y := by
        have hh := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ box i)).mp (mem_Icc.mp hv).2
        simpa only [Nat.mul_comm] using hh
      exact prefixRamanujan_label_sum_M0 A e hN f g hf hg P T S K D (2 ^ box i) Y hT hS hTS
        hM hY j i.val hR (hbWindowLower X block) (hbWindowUpper Y block) v hMv H hQ
    _ = (∑ v ∈ Icc 1 (Y / 2 ^ box i),
        ‖(hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)‖) *
          N ^ (30 * typeISmoothingExponent + 28 * DITail.omega) := (sum_mul _ _ _).symm
    _ ≤ (((Y : ℝ) / (2 ^ box i : ℕ)) * N ^ (2 / (10 : ℝ) ^ 18)) *
        N ^ (30 * typeISmoothingExponent + 28 * DITail.omega) :=
      mul_le_mul_of_nonneg_right hβ (by positivity)
    _ ≤ (N ^ (3 / 4 + 1 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18)) *
        N ^ (30 * typeISmoothingExponent + 28 * DITail.omega) := by gcongr
    _ = N ^ (3 / 4 + 30 * typeISmoothingExponent + 31 * DITail.omega) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      norm_num [DITail.omega]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent, DITail.omega])

end
end Erdos287.ClassicalDI.TypeI
