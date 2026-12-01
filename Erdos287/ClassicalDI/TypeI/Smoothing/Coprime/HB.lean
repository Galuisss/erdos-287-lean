import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.WeightedTail
import Erdos287.ClassicalDI.TypeI.Smoothing.HBGeometry
import Erdos287.ClassicalDI.Dispersion.GammaFactored.Mobius
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.HBPrefix

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem hbProductAbsoluteWeight_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (m : ℕ) (hm : 0 < m)
    (hmN : (m : ℝ) ≤ N ^ (3 : ℕ)) : hbProductAbsoluteWeight U j box selection m ≤ N ^ (5 * DITail.omega) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hτ : (m.divisors.card : ℝ) ≤ N ^ DITail.omega := by
    simpa only [pow_one, DITail.omega] using NonSpectral.divisor_pow_le_tiny_rpow_M0 hN hm hmN
      (show 1 ≤ sieveDimension from sieveDimension_pos)
  have hp (p : ℕ × ℕ) (hp : p ∈ m.divisorsAntidiagonal) :
      ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ * ‖(hbBoxRight U j box selection p.2 : ℂ)‖ ≤ N ^ (4 * DITail.omega) := by
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hp2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hp1N : (p.1 : ℝ) ≤ N ^ (3 : ℕ) :=
      (show (p.1 : ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd hm ⟨p.2, hprod.symm⟩).trans hmN
    have hp2N : (p.2 : ℝ) ≤ N ^ (3 : ℕ) :=
      (show (p.2 : ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd hm ⟨p.1, by rw [mul_comm, hprod]⟩).trans hmN
    have hl : ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
      simpa only [hbBoxRight, hbBoxLeft, compl_compl] using
        hb_right_plain_uniform_M0 hN hB hBN U j hj hj4 box hbox selectionᶜ p.1 hp1 hp1N
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) :=
        mul_le_mul hl (hb_right_plain_uniform_M0 hN hB hBN U j hj hj4 box hbox selection p.2 hp2 hp2N)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; norm_num [DITail.omega]
  calc
    _ ≤ ∑ _p ∈ m.divisorsAntidiagonal, N ^ (4 * DITail.omega) := sum_le_sum hp
    _ = (m.divisorsAntidiagonal.card : ℝ) * N ^ (4 * DITail.omega) := by simp
    _ ≤ N ^ DITail.omega * N ^ (4 * DITail.omega) :=
      mul_le_mul_of_nonneg_right ((show (m.divisorsAntidiagonal.card : ℝ) ≤ m.divisors.card by
        exact_mod_cast divisorsAntidiagonal_card_le_divisors m).trans hτ) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

def actualWFCoprimeHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S : ℕ) (Q : Finset ℕ)
    (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) : ℂ :=
  ∑ p ∈ productPairDomain Q,
    (hbBoxLeft U j box selection p.1 : ℂ) * (hbBoxRight U j box selection p.2 : ℂ) *
      Dispersion.GammaFactored.unitWFCoprimePoint A e N hN f g P T S (p.1 * p.2)

def actualWFCoprimePrefixHBBox {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (Q : Finset ℕ)
    (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) : ℂ :=
  ∑ p ∈ productPairDomain Q,
    (hbBoxLeft U j box selection p.1 : ℂ) * (hbBoxRight U j box selection p.2 : ℂ) *
      Dispersion.GammaFactored.unitWFCoprimePrefixPoint A e N hN f g P T S K D (p.1 * p.2)

theorem actualWFCoprimeHBBox_prefix_error_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (T S : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (Y D : ℕ)
    (hY : (Y : ℝ) ≤ N ^ (1 + 2 * DITail.omega)) (hDD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ))
    (hTD : T * S ≤ D ^ 2) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 Y)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    ‖actualWFCoprimeHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S Q U j box selection -
      actualWFCoprimePrefixHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S
        ⌊N ^ typeISmoothingExponent⌋₊ D Q U j box selection‖ ≤ N ^ (1 - typeISmoothingExponent / 2) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hY3 : (Y : ℝ) ≤ N ^ (3 : ℕ) := hY.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega])).trans_eq (Real.rpow_natCast N 3))
  let F : ℕ → ℂ := Dispersion.GammaFactored.unitWFCoprimeTailPoint A e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D
  unfold actualWFCoprimeHBBox actualWFCoprimePrefixHBBox
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ p ∈ productPairDomain Q, ‖(hbBoxLeft U j box selection p.1 : ℂ)‖ *
        ‖(hbBoxRight U j box selection p.2 : ℂ)‖ * ‖F (p.1 * p.2)‖ := by
      apply sum_congr rfl
      intro p hp
      rw [← mul_sub, Dispersion.GammaFactored.unitWFCoprimePoint_sub_prefix _ _ _ _ _ _ _ _ _ _ _ _ hTD, norm_mul, norm_mul]
    _ = ∑ m ∈ Q, hbProductAbsoluteWeight U j box selection m * ‖F m‖ :=
      hb_productPairDomain_abs_sum Q U j box selection (fun m => ‖F m‖)
    _ ≤ ∑ m ∈ Icc 1 Y, hbProductAbsoluteWeight U j box selection m * ‖F m‖ :=
      sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => mul_nonneg
        (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    _ ≤ N ^ (5 * DITail.omega) * ∑ m ∈ Icc 1 Y, ‖F m‖ := by
      rw [mul_sum]
      exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
        (hbProductAbsoluteWeight_M0 hN hB hBN U j hj hj4 box hbox selection m (mem_Icc.mp hm).1
          ((show (m : ℝ) ≤ Y by exact_mod_cast (mem_Icc.mp hm).2).trans hY3)) (norm_nonneg _)
    _ ≤ _ := actual_WF_coprime_centered_cube_tail_M0 A e hD hN f g hf hg P T S hT hS hTS Y D hY hDD

end
end Erdos287.ClassicalDI.TypeI
