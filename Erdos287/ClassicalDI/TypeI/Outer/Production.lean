import Erdos287.ClassicalDI.TypeI.Outer.Actual
import Erdos287.ClassicalDI.TypeI.Smoothing.All

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open Dispersion.GammaFactored
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension DICutoff.order

/-- The original coprime HB box, including both first-height branches. -/
theorem actualTypeI_coprimeHBBox_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * DITail.omega)) (auxBlock mainBlock : ℕ)
    (hblock : Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock))
    (w : ArithmeticFunction ℂ)
    (f : SplitData x (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) -
      3 * dyadicLabelExponent x auxBlock - τ) w)
    (T S D : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (hTD : T * S ≤ D ^ 2) (hDD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ))
    (Prime : Finset ℕ) (block j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B)
    (hactive : box ∈ activeFactorBoxes Prime block j)
    (hI : hbBoxTypeI (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box)
    (hxblock : x = Erdos287.FactorableUpper.dyadicUpper block)
    (X Y : ℕ) (hX : 0 < X) (hY : 0 < Y) (hprimeBlock : block ∈ dyadicSlices (Ioc X Y))
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖actualWFCoprimeHBBox A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f.long f.short
      (actualTypeIPairCarrier e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock mainBlock)
      T S (dyadicSlice (Ioc X Y) block) (dyadicHBCutoff block) j box
      (hbBoxOuterSelection (σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) block j box)‖ ≤
        x * x ^ (-(τ / 4)) + N ^ (1 - typeISmoothingExponent / 8) := by
  classical
  let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  let σ₀ := σ (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)
  let P := actualTypeIPairCarrier e N hN1 auxBlock mainBlock
  let sharp := actualWFCoprimeHBBox A e N hN1 f.long f.short P T S (dyadicSlice (Ioc X Y) block)
    (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box)
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx1 := hN1.trans_le hNx
  have hNblock : N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ) := by simpa only [← hxblock] using hNx
  have hσ : 1 / 4 ≤ σ₀ := (by norm_num : (1 / 4 : ℝ) ≤ 7 / 24).trans (groupable hblock).1.le
  have hcap : ∀ l ∈ firstPrefixLabels e N hN1 P T S,
      (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) ≤ firstPairModulusCap A e auxBlock mainBlock := by
    intro l hl
    exact_mod_cast firstPrefix_modulus_le_cap A e N hN1 auxBlock mainBlock T S hl
  have hcap3 : (firstPairModulusCap A e auxBlock mainBlock : ℝ) ≤ N ^ (3 : ℕ) :=
    (firstPairModulusCap_size_M0 A e hD hN hNx hxN auxBlock mainBlock hblock).trans
      ((Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)).trans_eq (Real.rpow_natCast N 3))
  obtain ⟨i, hi, hsel, hM, hsmooth⟩ := actualWFCoprimeHBBox_to_principal_M0 A e hD hN f.long f.short
    f.long_norm f.short_norm P T S D hT hS hTS hTD hDD σ₀ hσ block j hNblock hj hj4 box hB hBN hbox hI
    X Y hY hYN (firstPairModulusCap A e auxBlock mainBlock) hcap hcap3
  let m := scaleExponent x ((2 ^ box i - 1 : ℕ) : ℝ)
  by_cases hm : m ≤ dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 1 / 100
  · let main := actualFirstPrefixPrincipal A e N hN1 f.long f.short P T S ⌊N ^ typeISmoothingExponent⌋₊ D
      (Icc 1 (Y / 2 ^ box i))
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v : ℂ))
      (jointHBProfile N hN1 box i hM X Y)
      (fun _ => firstPairCutoff A e N ((2 ^ box i : ℕ) : ℝ) auxBlock mainBlock)
    have hmain : ‖main‖ ≤ x * x ^ (-(τ / 4)) := actualFirstPrefixPrincipal_hb_bound_M0 A e hD hN hNx hxN
      auxBlock mainBlock hblock w f T S D hT hS Prime block j hj hj4 box hB hBN hbox hactive hI hxblock
      i hM hsel hm X Y hX hY hprimeBlock hYN
    have hs : ‖sharp - main‖ ≤ N ^ (1 - typeISmoothingExponent / 8) := hsmooth
    exact (norm_le_norm_sub_add sharp main).trans ((add_le_add hs hmain).trans_eq (add_comm _ _))
  · have hMscale : (0 : ℝ) < ((2 ^ box i - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 ^ box i - 1 by omega)
    have hMpow : x ^ m ≤ ((2 ^ box i : ℕ) : ℝ) := by
      dsimp only [m]
      rw [rpow_scaleExponent hx1 hMscale]
      exact_mod_cast Nat.sub_le (2 ^ box i) 1
    have hLow : ∀ i' : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length,
        hbBoxOuterSelection σ₀ block j box = {i'} →
        ∀ l ∈ firstPrefixLabels e N hN1 P T S,
          (firstLabelModulus A e l.1 l.2.1 l.2.2 : ℝ) / (2 ^ box i' : ℕ) ≤ N ^ (-(99 / 10000 : ℝ)) := by
      intro i' hsel' l hl
      have hii : i' = i := by
        have hh : i' ∈ ({i} : Finset _) := by rw [← hsel, hsel']; exact mem_singleton_self _
        exact mem_singleton.mp hh
      subst i'
      exact firstPrefix_very_low_height_M0 A e hD hN hNx hMpow auxBlock mainBlock T S (lt_of_not_ge hm) hl
    have hl : ‖sharp‖ ≤ N ^ (1 - typeISmoothingExponent / 8) :=
      actualWFCoprimeHBBox_low_M0 A e hD hN f.long f.short f.long_norm f.short_norm P T S D
        hT hS hTS hTD hDD σ₀ hσ block j hNblock hj hj4 box hB hBN hbox hI X Y hY hYN hLow
    exact hl.trans (le_add_of_nonneg_left (mul_nonneg (hN0.trans_le hNx).le (by positivity)))

end
end Erdos287.ClassicalDI.TypeI
