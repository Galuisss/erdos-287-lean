import Erdos287.ClassicalDI.TypeI.Outer.HB
import Erdos287.ClassicalDI.TypeI.SourceInterval

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open Dispersion.GammaFactored
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension DICutoff.order

theorem actualFirstPrefixPrincipal_hb_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * DITail.omega)) (auxBlock mainBlock : ℕ)
    (hblock : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock))
    (w : ArithmeticFunction ℂ)
    (f : SplitData x (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) -
      3 * dyadicLabelExponent x auxBlock - τ) w)
    (T S D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (Prime : Finset ℕ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (hactive : box ∈ activeFactorBoxes Prime block j)
    (hI : hbBoxTypeI (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box)
    (hxblock : x = Erdos287.FactorableUpper.dyadicUpper block)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (hsel : hbBoxOuterSelection (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box = {i})
    (hm : scaleExponent x ((2 ^ box i - 1 : ℕ) : ℝ) ≤
      dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 1 / 100)
    (X Y : ℕ) (hX : 0 < X) (hY : 0 < Y) (hprimeBlock : block ∈ dyadicSlices (Ioc X Y))
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖actualFirstPrefixPrincipal A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f.long f.short
      (actualTypeIPairCarrier e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock mainBlock)
      T S ⌊N ^ typeISmoothingExponent⌋₊ D (Icc 1 (Y / 2 ^ box i))
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box
        (hbBoxOuterSelection (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box) v : ℂ))
      (jointHBProfile N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) box i hM X Y)
      (fun _ => firstPairCutoff A e N ((2 ^ box i : ℕ) : ℝ) auxBlock mainBlock)‖ ≤ x * x ^ (-(τ / 4)) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hY3 : (Y : ℝ) ≤ N ^ (3 : ℕ) := hYN.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_natCast N 3))
  let σ₀ := σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)
  let β : ℕ → ℂ := fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v : ℂ)
  have hMsel : boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) = (2 : ℕ) ^ box i := by
    rw [hsel, boxSelectedLower, prod_singleton]
  have hM0 : (0 : ℝ) < ((2 ^ box i - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 ^ box i - 1 by omega)
  have hMlo : (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) / 2 ≤
      ((2 ^ box i - 1 : ℕ) : ℝ) := by
    rw [hMsel, Nat.cast_sub (by omega : 1 ≤ 2 ^ box i), Nat.cast_one]
    have hh : (2 : ℝ) ≤ ((2 ^ box i : ℕ) : ℝ) := by exact_mod_cast hM
    linarith only [hh]
  have hMhi : ((2 ^ box i - 1 : ℕ) : ℝ) ≤ boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) := by
    rw [hMsel]
    exact_mod_cast Nat.sub_le (2 ^ box i) 1
  apply actualFirstPrefixPrincipal_hb_paid_transfer_M0 A e hN hNx f.long f.short auxBlock mainBlock T S D hT hS
    σ₀ block j box hB hBN hbox i hM X Y hX hY hprimeBlock hYN
  intro p d hd br hbr bc hbc bv hbv
  have hd0 := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hdcap : (d : ℝ) ≤ x ^ typeISmoothingExponent := by
    apply le_trans _ (Real.rpow_le_rpow hN0.le hNx (by norm_num [typeISmoothingExponent]))
    exact (show (d : ℝ) ≤ ⌊N ^ typeISmoothingExponent⌋₊ by exact_mod_cast (mem_filter.mp hd).2).trans
      (Nat.floor_le (Real.rpow_nonneg hN0.le _))
  let R := dyadicSlice ((Icc 1 (T / d)).filter (fun r => f.long (d * r) ≠ 0)) br
  let C := dyadicSlice ((Icc 1 (S / d)).filter (fun c => f.short (d * c) ≠ 0)) bc
  let V := dyadicSlice ((Icc 1 (Y / 2 ^ box i)).filter (fun v => β v ≠ 0)) bv
  have hR : R ⊆ Ico (2 ^ br) (2 * 2 ^ br) :=
    typeIFirst_dyadicSlice_Ico _ (fun r hr => (mem_Icc.mp (mem_filter.mp hr).1).1) br
  have hC : C ⊆ Ico (2 ^ bc) (2 * 2 ^ bc) :=
    typeIFirst_dyadicSlice_Ico _ (fun c hc => (mem_Icc.mp (mem_filter.mp hc).1).1) bc
  have hV : V ⊆ Ico (2 ^ bv) (2 ^ (bv + 1)) := by
    simpa only [pow_succ, mul_comm] using
      typeIFirst_dyadicSlice_Ico ((Icc 1 (Y / 2 ^ box i)).filter (fun v => β v ≠ 0))
        (fun v hv => (mem_Icc.mp (mem_filter.mp hv).1).1) bv
  have hfR : ∀ r ∈ R, f.long (d * r) ≠ 0 := fun r hr => (mem_filter.mp (mem_filter.mp hr).1).2
  have hfC : ∀ c ∈ C, f.short (d * c) ≠ 0 := fun c hc => (mem_filter.mp (mem_filter.mp hc).1).2
  have hβV : ∀ v ∈ V, hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v ≠ 0 := by
    intro v hv hz
    have hh := (mem_filter.mp (mem_filter.mp hv).1).2
    apply hh
    dsimp only [β]
    rw [hz, Complex.ofReal_zero]
  have hβ : ∀ v ∈ V, ‖outerLogTwist β p.2 v‖ ≤ N ^ (2 * DITail.omega) := by
    intro v hv
    have hvi := mem_Icc.mp (mem_filter.mp (mem_filter.mp hv).1).1
    rw [outerLogTwist_norm]
    apply (hb_right_plain_uniform_M0 hN hB hBN _ j hj hj4 box hbox _ v hvi.1
      ((show (v : ℝ) ≤ Y by exact_mod_cast hvi.2.trans (Nat.div_le_self _ _)).trans hY3)).trans_eq
    congr 1
    norm_num [DITail.omega]
  have hRN : ∀ r ∈ R, ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    intro r hr
    have hh := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hr).1).1).2
    have hp : d * r ≤ T := by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hh
    exact (show ((d * r : ℕ) : ℝ) ≤ T by exact_mod_cast hp).trans hT
  have hCN : ∀ c ∈ C, ((d * c : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    intro c hc
    have hh := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hc).1).1).2
    have hp : d * c ≤ S := by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hh
    exact (show ((d * c : ℕ) : ℝ) ≤ S by exact_mod_cast hp).trans hS
  have hp := sourceIntervalBlock_paid_M0 A e hD hN hNx hxN hM0 auxBlock mainBlock hblock w f
    d (2 ^ br) (2 ^ bc) bv hd0 (Nat.two_pow_pos _) (Nat.two_pow_pos _) hdcap Prime block j hj hj4 box
    hactive hI hxblock hMlo hMhi hm (outerLogTwist β p.2) (2 * Real.pi * (p.1 - p.2)) R C V
    hR hC hV hfR hfC hβV hβ hRN hCN
  rw [hMsel] at hp
  simpa only [mul_comm] using hp

end
end Erdos287.ClassicalDI.TypeI
