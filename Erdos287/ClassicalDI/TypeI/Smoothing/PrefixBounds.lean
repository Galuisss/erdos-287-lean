import Erdos287.ClassicalDI.TypeI.Smoothing.PrefixWeights
import Erdos287.ClassicalDI.TypeI.Smoothing.Low

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem prefixSchwartzTail_joint_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) (hY : 0 < Y) (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (H : FirstLabel → ℝ)
    (hQ : ∀ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) ≤ N ^ (3 : ℕ))
    (hH : ∀ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      typeIPowerHeight N ((2 ^ box i : ℕ) : ℝ) (firstLabelModulus A e l.1 l.2.1 l.2.2) ≤ H l) :
    ‖prefixSchwartzTail A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S K D
      (Icc 1 (Y / 2 ^ box i))
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (jointHBProfile N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) box i hM X Y) H‖ ≤ N ^ (-86 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hR := hb_endpoint_cap_M0 hN hB hBN _ j box hbox i
  have hW := firstPrefixWeight_l1_eight_M0 e hN g hg P T S K D hT hS
  have hβ := hb_short_interval_l1_square_M0 hN (show 0 < 2 ^ box i by positivity)
    hB hBN hYN _ j hj hj4 box hbox (hbBoxOuterSelection σ block j box)
  unfold prefixSchwartzTail actualFirstSchwartzTailSum
  apply (label_window_norm_bound _ _ _ _ _ (by positivity : 0 ≤ N ^ (-96 : ℝ)) ?_).trans
  · calc
      _ ≤ N ^ (8 : ℕ) * N ^ (2 : ℕ) * N ^ (-96 : ℝ) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast N 8, ← Real.rpow_natCast N 2, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1
        norm_num
  · intro l hl v hv
    have hd := prefixLabel_data e N _ P T S hl
    have hrN := (show (l.2.2 : ℝ) ≤ T by exact_mod_cast (mem_Icc.mp hd.2.2.1).2).trans hT
    have hMv : 2 ^ box i * v ≤ Y := by
      have hh := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ box i)).mp (mem_Icc.mp hv).2
      simpa only [Nat.mul_comm] using hh
    exact actualFirstSchwartzTail_joint_M0 A e hN (2 ^ box i) Y hM hY j i.val
      (hbWindowLower X block) (hbWindowUpper Y block) Y v hR (min_le_left _ _)
      (mem_Icc.mp hv).1 hMv f hf l.1 l.2.1 l.2.2 (mem_Icc.mp hd.2.2.1).1 hrN (hQ l hl) (hH l hl)

theorem prefixSchwartzPoisson_joint_low_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : (T : ℝ) * S ≤ N ^ (3 : ℕ))
    (σ : ℝ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) (hY : 0 < Y) (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hLow : ∀ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) / (2 ^ box i : ℕ) ≤ N ^ (-(99 / 10000 : ℝ))) :
    ‖prefixSchwartzPoisson A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S K D
      (Icc 1 (Y / 2 ^ box i))
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (jointHBProfile N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) box i hM X Y)‖ ≤ N ^ (-4 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hR := hb_endpoint_cap_M0 hN hB hBN _ j box hbox i
  have hW := firstPrefixWeight_l1_M0 e hN g hg P T S K D hT hS
  have hβ := hb_short_interval_l1_M0 (M := 2 ^ box i) hN hB hBN hYN _ j hj hj4 box hbox
    (hbBoxOuterSelection σ block j box)
  have hMr : (0 : ℝ) < (2 ^ box i : ℕ) := by positivity
  unfold prefixSchwartzPoisson actualFirstSchwartzPoissonSum
  apply (label_window_norm_bound _ _ _ _ _ (by positivity : 0 ≤
    ((2 ^ box i : ℕ) : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) * N ^ (-9 : ℝ)) ?_).trans
  · calc
      _ ≤ ((T : ℝ) * S * N ^ (2 * δ + 2 / (10 : ℝ) ^ 18)) *
          (((Y : ℝ) / (2 ^ box i : ℕ)) * N ^ (2 / (10 : ℝ) ^ 18)) *
            (((2 ^ box i : ℕ) : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) * N ^ (-9 : ℝ)) := by gcongr
      _ = ((T : ℝ) * S) * Y * N ^ (2 * δ + 6 / (10 : ℝ) ^ 18 - 9) := by
        rw [show N ^ (2 * δ + 6 / (10 : ℝ) ^ 18 - 9) =
          N ^ (2 * δ + 2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) * N ^ (-9 : ℝ) by
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring]
        field_simp
      _ ≤ N ^ (3 : ℕ) * N ^ (1 + 1 / (10 : ℝ) ^ 18) * N ^ (2 * δ + 6 / (10 : ℝ) ^ 18 - 9) := by gcongr
      _ = N ^ (-5 + 2 * δ + 7 / (10 : ℝ) ^ 18) := by
        rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ])
  · intro l hl v hv
    have hd := prefixLabel_data e N _ P T S hl
    have hrN := (show (l.2.2 : ℝ) ≤ T by exact_mod_cast (mem_Icc.mp hd.2.2.1).2).trans hT
    have hMv : 2 ^ box i * v ≤ Y := by
      have hh := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ box i)).mp (mem_Icc.mp hv).2
      simpa only [Nat.mul_comm] using hh
    exact actualFirstSchwartzPoisson_joint_low_M0 A e hN (2 ^ box i) Y hM hY j i.val hR
      (hbWindowLower X block) (hbWindowUpper Y block) v hMv f hf l.1 l.2.1 l.2.2
      (mem_Icc.mp hd.2.2.1).1 hrN (hLow l hl)

end
end Erdos287.ClassicalDI.TypeI
