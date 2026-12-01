import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.JointSmoothing

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actualWFCoprimeHBBox_to_poisson_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (T S D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hTD : T * S ≤ D ^ 2)
    (hDD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ)) (σ : ℝ) (hσ : 1 / 4 ≤ σ)
    (block j : ℕ) (hNx : N ≤ FactorableUpper.dyadicUpper block) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (hI : hbBoxTypeI σ block j box) (X Y : ℕ) (hY0 : 0 < Y)
    (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧ ∃ hM : 2 ≤ 2 ^ box i,
      ‖actualWFCoprimeHBBox A e N hN1 f g P T S (dyadicSlice (Ioc X Y) block)
        (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) -
        prefixSchwartzPoisson A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D
          (Icc 1 (Y / 2 ^ box i))
          (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (jointHBProfile N hN1 box i hM X Y)‖ ≤ N ^ (1 - typeISmoothingExponent / 6) := by
  classical
  intro hN1
  have hN0 := Threshold.pos_of_quarter_le hN
  obtain ⟨i, hi, hsel, hM, hsmooth⟩ := actualWFCoprimePrefixHBBox_jointSmoothing_M0 A e hD hN f g hf hg P T S
    ⌊N ^ typeISmoothingExponent⌋₊ D hT hS hTS σ hσ block j hNx hj hj4 box hB hBN hbox hI X Y hY0 hY
  refine ⟨i, hi, hsel, hM, ?_⟩
  let V := Icc 1 (Y / 2 ^ box i)
  let β : ℕ → ℂ := fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
  let ψ := jointHBProfile N hN1 box i hM X Y
  have hψ : ∀ v ∈ V, ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ v x = 0 := by
    intro v hv
    exact typeIJointSchwartz_finite_nat_support DICutoff.order
      (typeILongWidth_pos hN0 (Nat.two_pow_pos _)) (typeILongWidth_pos hN0 hY0) j i.val
      (2 ^ box i - 1) (2 * 2 ^ box i - 1) (hbWindowLower X block) (hbWindowUpper Y block) Y v
      (by omega) (min_le_left _ _) (mem_Icc.mp hv).1
  have heq := prefixPhysical_eq_poisson A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ Y hψ
  change ‖_ - prefixSchwartzPoisson A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ‖ ≤ _
  rw [← heq]
  have hsub : dyadicSlice (Ioc X Y) block ⊆ Icc 1 Y := by
    intro m hm
    have hh := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega, hh.2⟩
  have hcop := actualWFCoprimeHBBox_prefix_error_M0 A e hD hN f g hf hg P T S hT hS hTS Y D
    (hY.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [DITail.omega]))) hDD hTD
    _ hsub hB hBN _ j hj hj4 box hbox (hbBoxOuterSelection σ block j box)
  have htri (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    calc
      _ = ‖(a - b) + (b - c)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  apply ((htri _ _ _).trans (add_le_add hcop hsmooth)).trans
  have hpow := Real.rpow_le_rpow_of_exponent_le hN1.le
    (by norm_num [typeISmoothingExponent] : 1 - typeISmoothingExponent / 2 ≤ 1 - typeISmoothingExponent / 4)
  have htwo : (2 : ℝ) ≤ N ^ DITail.omega := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  calc
    _ ≤ 2 * N ^ (1 - typeISmoothingExponent / 4) := by linarith only [hpow]
    _ ≤ N ^ DITail.omega * N ^ (1 - typeISmoothingExponent / 4) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [DITail.omega, typeISmoothingExponent])

end
end Erdos287.ClassicalDI.TypeI
