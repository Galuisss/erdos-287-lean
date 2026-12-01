import Erdos287.ClassicalDI.TypeI.Outer.Closed
import Erdos287.ClassicalDI.TypeI.Smoothing.HBSource
import Erdos287.ClassicalDI.TypeI.Geometry.PairCutoff
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GammaHBProfiles

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension DICutoff.order

theorem actualFirstPrefixPrincipal_hb_paid_transfer_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (f g : ArithmeticFunction ℂ)
    (auxBlock mainBlock T S D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (σ : ℝ) (block j : ℕ) (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (X Y : ℕ) (hX : 0 < X) (hY : 0 < Y) (hblock : block ∈ dyadicSlices (Ioc X Y))
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hLocal : ∀ p : ℝ × ℝ,
      ∀ d ∈ (Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊),
      ∀ br ∈ dyadicSlices ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)),
      ∀ bc ∈ dyadicSlices ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)),
      ∀ bv ∈ dyadicSlices ((Icc 1 (Y / 2 ^ box i)).filter
        (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) ≠ 0)),
      ‖actualFirstIntervalBlock A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f g auxBlock d
        (outerLogTwist (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ)) p.2)
        ((2 ^ box i - 1 : ℕ) : ℝ) (2 * Real.pi * (p.1 - p.2))
        (firstPairCutoff A e N ((2 ^ box i : ℕ) : ℝ) auxBlock mainBlock)
        (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
        (dyadicSlice ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)) br)
        (dyadicSlice ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)) bc)
        (dyadicSlice ((Icc 1 (Y / 2 ^ box i)).filter
          (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) ≠ 0)) bv)‖ *
            x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) ≤
          x * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ) * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11)) :
    ‖actualFirstPrefixPrincipal A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
      (actualTypeIPairCarrier e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock mainBlock)
      T S ⌊N ^ typeISmoothingExponent⌋₊ D (Icc 1 (Y / 2 ^ box i))
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (jointHBProfile N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) box i hM X Y)
      (fun _ => firstPairCutoff A e N ((2 ^ box i : ℕ) : ℝ) auxBlock mainBlock)‖ ≤ x * x ^ (-(τ / 4)) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hRcap := hb_endpoint_cap_M0 hN hB hBN _ j box hbox i
  have hw := typeIFirst_hb_profile_window X Y block hX hblock
  have hT10 := hT.trans (pow_le_pow_right₀ hN1 (by norm_num : (3 : ℕ) ≤ 10))
  have hS10 := hS.trans (pow_le_pow_right₀ hN1 (by norm_num : (3 : ℕ) ≤ 10))
  have hY10 : (Y : ℝ) ≤ N ^ (10 : ℕ) := hYN.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_natCast N 10))
  have hV : Icc 1 (Y / 2 ^ box i) ⊆ Icc 1 Y := by
    intro v hv
    exact mem_Icc.mpr ⟨(mem_Icc.mp hv).1, (mem_Icc.mp hv).2.trans (Nat.div_le_self _ _)⟩
  have hRMscale : (((2 * 2 ^ box i - 1 : ℕ) : ℝ)) ≤ 4 * ((2 ^ box i - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * 2 ^ box i - 1 ≤ 4 * (2 ^ box i - 1) by omega)
  have hb := actualFirstPrefixPrincipal_joint_paid_transfer_M0 A e hN hNx f g auxBlock mainBlock T S D
    (2 ^ box i) Y (2 ^ box i - 1) (2 * 2 ^ box i - 1)
    (Nat.two_pow_pos _) hY (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast Nat.sub_le (2 * 2 ^ box i) 1) hRcap
    (show (0 : ℝ) < hbWindowLower X block by exact_mod_cast hw.1)
    (show (0 : ℝ) < hbWindowUpper Y block by exact_mod_cast hw.2.1)
    (show (hbWindowLower X block : ℝ) ≤ hbWindowUpper Y block by exact_mod_cast hw.2.2.1)
    (show (hbWindowUpper Y block : ℝ) ≤ 4 * (hbWindowLower X block : ℝ) by exact_mod_cast hw.2.2.2.1)
    (show (hbWindowUpper Y block : ℝ) ≤ 2 * (Y : ℝ) by exact_mod_cast hw.2.2.2.2)
    j i.val (Icc 1 (Y / 2 ^ box i)) hV
    (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
    hT10 hS10 hY10 (Mscale := ((2 ^ box i - 1 : ℕ) : ℝ))
    (H := firstPairCutoff A e N ((2 ^ box i : ℕ) : ℝ) auxBlock mainBlock)
    (by exact_mod_cast (show 0 < 2 ^ box i - 1 by omega)) le_rfl hRMscale hLocal
  exact hb

end
end Erdos287.ClassicalDI.TypeI
