import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.JointSmoothing
import Erdos287.ClassicalDI.TypeI.Smoothing.PrefixCorrection

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

private theorem complex_norm_sub_triangle (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  calc
    _ = ‖(a - b) + (b - c)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _

theorem actualWFCoprimeHBBox_to_principal_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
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
    (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) (Qcap : ℝ)
    (hcap : ∀ l ∈ firstPrefixLabels e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P T S,
      (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) ≤ Qcap) (hQcap : Qcap ≤ N ^ (3 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ∃ i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
      j ≤ i.val ∧ hbBoxOuterSelection σ block j box = {i} ∧ ∃ hM : 2 ≤ 2 ^ box i,
      ‖actualWFCoprimeHBBox A e N hN1 f g P T S (dyadicSlice (Ioc X Y) block)
        (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) -
        actualFirstPrefixPrincipal A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D
          (Icc 1 (Y / 2 ^ box i))
          (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
          (jointHBProfile N hN1 box i hM X Y)
          (fun _ => typeIPowerHeight N ((2 ^ box i : ℕ) : ℝ) Qcap)‖ ≤ N ^ (1 - typeISmoothingExponent / 8) := by
  classical
  intro hN1
  have hN0 := Threshold.pos_of_quarter_le hN
  obtain ⟨i, hi, hsel, hM, hsmooth⟩ := actualWFCoprimePrefixHBBox_jointSmoothing_M0 A e hD hN f g hf hg P T S
    ⌊N ^ typeISmoothingExponent⌋₊ D hT hS hTS σ hσ block j hNx hj hj4 box hB hBN hbox hI X Y hY0 hY
  refine ⟨i, hi, hsel, hM, ?_⟩
  let H : FirstLabel → ℝ := fun _ => typeIPowerHeight N ((2 ^ box i : ℕ) : ℝ) Qcap
  let V := Icc 1 (Y / 2 ^ box i)
  let β : ℕ → ℂ := fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)
  let ψ := jointHBProfile N hN1 box i hM X Y
  let sharp := actualWFCoprimeHBBox A e N hN1 f g P T S (dyadicSlice (Ioc X Y) block)
    (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)
  let pref := actualWFCoprimePrefixHBBox A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D
    (dyadicSlice (Ioc X Y) block) (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box)
  let phys := prefixPhysical A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ Y
  let main := actualFirstPrefixPrincipal A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ H
  let ram := prefixRamanujan A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ H
  let tail := prefixSchwartzTail A e N hN1 f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ H
  have hQ : ∀ l ∈ firstPrefixLabels e N hN1 P T S,
      (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) ≤ N ^ (3 : ℕ) := fun l hl => (hcap l hl).trans hQcap
  have hH : ∀ l ∈ firstPrefixLabels e N hN1 P T S,
      typeIPowerHeight N ((2 ^ box i : ℕ) : ℝ) (firstLabelModulus A e l.1 l.2.1 l.2.2) ≤ H l :=
    fun l hl => typeIPowerHeight_mono_modulus hN0.le (by positivity) (hcap l hl)
  have htail : ‖tail‖ ≤ N ^ (-86 : ℝ) := prefixSchwartzTail_joint_M0 A e hN f g hf hg P T S
    ⌊N ^ typeISmoothingExponent⌋₊ D hT hS σ block j hj hj4 box hB hBN hbox i hM X Y hY0 hY H hQ hH
  have hram : ‖ram‖ ≤ N ^ (4 / 5 : ℝ) := prefixRamanujan_joint_M0 A e hN f g hf hg P T S
    ⌊N ^ typeISmoothingExponent⌋₊ D hT hS hTS σ block j hj hj4 box hB hBN hbox i hM
    (hb_typeI_selected_scale_lower hN1.le hNx hσ box hI i hsel) X Y hY0 hY H hQ
  have hψ : ∀ v ∈ V, ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ v x = 0 := by
    intro v hv
    exact typeIJointSchwartz_finite_nat_support DICutoff.order
      (typeILongWidth_pos hN0 (Nat.two_pow_pos _)) (typeILongWidth_pos hN0 hY0) j i.val
      (2 ^ box i - 1) (2 * 2 ^ box i - 1) (hbWindowLower X block) (hbWindowUpper Y block) Y v
      (by omega) (min_le_left _ _) (mem_Icc.mp hv).1
  have hsplit : phys = main - ram + tail := prefixPhysical_split A e N hN1 f g P T S
    ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ Y H hψ
  have hsource : ‖phys - main‖ ≤ N ^ (4 / 5 : ℝ) + N ^ (-86 : ℝ) := by
    calc
      _ = ‖-ram + tail‖ := by rw [hsplit]; congr 1; ring
      _ ≤ ‖-ram‖ + ‖tail‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_neg]; exact add_le_add hram htail
  have hsub : dyadicSlice (Ioc X Y) block ⊆ Icc 1 Y := by
    intro m hm
    have hh := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega, hh.2⟩
  have hcop : ‖sharp - pref‖ ≤ N ^ (1 - typeISmoothingExponent / 2) :=
    actualWFCoprimeHBBox_prefix_error_M0 A e hD hN f g hf hg P T S hT hS hTS Y D
      (hY.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [DITail.omega]))) hDD hTD
      _ hsub hB hBN _ j hj hj4 box hbox _
  have hb : ‖sharp - main‖ ≤ N ^ (1 - typeISmoothingExponent / 2) +
      (N ^ (1 - typeISmoothingExponent / 4) + (N ^ (4 / 5 : ℝ) + N ^ (-86 : ℝ))) :=
    (complex_norm_sub_triangle sharp pref main).trans (add_le_add hcop
      ((complex_norm_sub_triangle pref phys main).trans (add_le_add hsmooth hsource)))
  have hpow₁ := Real.rpow_le_rpow_of_exponent_le hN1.le
    (by norm_num [typeISmoothingExponent] : 1 - typeISmoothingExponent / 2 ≤ 1 - typeISmoothingExponent / 4)
  have hpow₂ := Real.rpow_le_rpow_of_exponent_le hN1.le
    (by norm_num [typeISmoothingExponent] : (4 / 5 : ℝ) ≤ 1 - typeISmoothingExponent / 4)
  have hpow₃ := Real.rpow_le_rpow_of_exponent_le hN1.le
    (by norm_num [typeISmoothingExponent] : (-86 : ℝ) ≤ 1 - typeISmoothingExponent / 4)
  have htwo : (2 : ℝ) ≤ N ^ DITail.omega := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  have hfour : (4 : ℝ) ≤ N ^ (2 * DITail.omega) := by
    calc
      _ ≤ (N ^ DITail.omega) ^ (2 : ℕ) := by nlinarith only [htwo]
      _ = _ := by rw [← Real.rpow_mul_natCast hN0.le]; congr 1; ring
  apply hb.trans
  calc
    _ ≤ 4 * N ^ (1 - typeISmoothingExponent / 4) := by linarith only [hpow₁, hpow₂, hpow₃]
    _ ≤ N ^ (2 * DITail.omega) * N ^ (1 - typeISmoothingExponent / 4) := mul_le_mul_of_nonneg_right hfour (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [DITail.omega, typeISmoothingExponent])

end
end Erdos287.ClassicalDI.TypeI
