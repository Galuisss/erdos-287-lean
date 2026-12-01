import Erdos287.ClassicalDI.TypeI.Smoothing.PrefixSource
import Erdos287.ClassicalDI.TypeI.Smoothing.HBSource

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem prefixLabel_data {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (P : Finset (ℕ × ℕ)) (T S : ℕ) {l : FirstLabel}
    (hl : l ∈ firstPrefixLabels e N hN P T S) :
    l.1 ∈ Icc 1 S ∧ l.2.1 ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support ∧
      l.2.2 ∈ Icc 1 T ∧ (l.2.2 * l.1, l.2.1) ∈ P := by
  have hh := mem_filter.mp hl
  have hs := mem_product.mp hh.1
  have haux := mem_product.mp hs.2
  exact ⟨hs.1, haux.1, haux.2, hh.2⟩

theorem commonMoebiusPrefix_norm_le (K D r s : ℕ) (hr : 0 < r) :
    ‖commonMoebiusPrefix K D r s‖ ≤ (r.divisors.card : ℝ) := by
  classical
  let E := ((Icc 1 D).filter (fun d => d ≤ K)).filter (fun d => d ∣ r ∧ d ∣ s)
  have hE : E ⊆ r.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2.1, hr.ne'⟩
  have hμ (d : ℕ) : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  calc
    _ = ‖∑ d ∈ E, (ArithmeticFunction.moebius d : ℂ)‖ := by dsimp only [E]; rw [sum_filter]; rfl
    _ ≤ ∑ _d ∈ E, (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun d hd => hμ d)
    _ = (E.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hE

theorem firstPrefixWeight_bound_M0 {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (g : ArithmeticFunction ℂ) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    {l : FirstLabel} (hl : l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S) :
    ‖firstPrefixWeight g K D l‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hd := prefixLabel_data e N _ P T S hl
  have hrN := (show (l.2.2 : ℝ) ≤ T by exact_mod_cast (mem_Icc.mp hd.2.2.1).2).trans hT
  have hsN := (show (l.1 : ℝ) ≤ S by exact_mod_cast (mem_Icc.mp hd.1).2).trans hS
  have hdiv : (l.2.2.divisors.card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    simpa only [pow_one] using NonSpectral.divisor_pow_le_tiny_rpow_M0 hN
      (mem_Icc.mp hd.2.2.1).1 hrN (show 1 ≤ sieveDimension from Nat.one_le_iff_ne_zero.mpr (ne_of_gt sieveDimension_pos))
  have hμ := (commonMoebiusPrefix_norm_le K D l.2.2 l.1 (mem_Icc.mp hd.2.2.1).1).trans hdiv
  unfold firstPrefixWeight
  rw [norm_mul]
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
      mul_le_mul (actual_wf_factor_uniform_M26 (Threshold.legacy_quarter_le hN) g hg
        (mem_Icc.mp hd.1).1 hsN) hμ (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem firstPrefixLabels_card_le {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (P : Finset (ℕ × ℕ)) (T S : ℕ) :
    ((firstPrefixLabels e N hN P T S).card : ℝ) ≤ (T : ℝ) * S * N ^ (2 * δ) := by
  have haux := retainedLabelCarrier_card_le e hN
  calc
    _ ≤ (S : ℝ) *
        ((retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support).card * (T : ℝ)) := by
      have hc := card_le_card (filter_subset (fun l : FirstLabel => (l.2.2 * l.1, l.2.1) ∈ P)
        ((Icc 1 S) ×ˢ (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support ×ˢ Icc 1 T)))
      simpa only [firstPrefixLabels, card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul] using
        (show ((firstPrefixLabels e N hN P T S).card : ℝ) ≤
          (((Icc 1 S) ×ˢ (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support ×ˢ Icc 1 T)).card : ℝ)
          by exact_mod_cast hc)
    _ ≤ (S : ℝ) * (N ^ (2 * δ) * T) := by gcongr
    _ = _ := by ring

theorem firstPrefixWeight_l1_M0 {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (g : ArithmeticFunction ℂ) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      ‖firstPrefixWeight g K D l‖) ≤ (T : ℝ) * S * N ^ (2 * δ + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  calc
    _ ≤ ∑ _l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
        N ^ (2 / (10 : ℝ) ^ 18) := sum_le_sum fun l hl => firstPrefixWeight_bound_M0 e hN g hg P T S K D hT hS hl
    _ = ((firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S).card : ℝ) *
        N ^ (2 / (10 : ℝ) ^ 18) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((T : ℝ) * S * N ^ (2 * δ)) * N ^ (2 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right (firstPrefixLabels_card_le e _ P T S) (by positivity)
    _ = _ := by rw [Real.rpow_add hN0]; ring

theorem firstPrefixWeight_l1_eight_M0 {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (g : ArithmeticFunction ℂ) (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      ‖firstPrefixWeight g K D l‖) ≤ N ^ (8 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  apply (firstPrefixWeight_l1_M0 e hN g hg P T S K D hT hS).trans
  calc
    _ ≤ N ^ (3 : ℕ) * N ^ (3 : ℕ) * N ^ (2 * δ + 2 / (10 : ℝ) ^ 18) := by gcongr
    _ = N ^ (6 + 2 * δ + 2 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      norm_num
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ])).trans_eq (Real.rpow_natCast N 8)

theorem label_window_norm_bound (E : Finset FirstLabel) (W : FirstLabel → ℂ)
    (V : Finset ℕ) (β : ℕ → ℂ) (F : FirstLabel → ℕ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hF : ∀ l ∈ E, ∀ v ∈ V, ‖F l v‖ ≤ B) :
    ‖∑ l ∈ E, W l * ∑ v ∈ V, β v * F l v‖ ≤ (∑ l ∈ E, ‖W l‖) * (∑ v ∈ V, ‖β v‖) * B := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l ∈ E, ‖W l‖ * ((∑ v ∈ V, ‖β v‖) * B) := by
      apply sum_le_sum
      intro l hl
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ v ∈ V, ‖β v‖ * B := by
          apply sum_le_sum
          intro v hv
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hF l hl v hv) (norm_nonneg _)
        _ = _ := (sum_mul _ _ _).symm
    _ = _ := by rw [← sum_mul]; ring

end
end Erdos287.ClassicalDI.TypeI
