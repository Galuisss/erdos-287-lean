import Erdos287.ClassicalDI.Dispersion.GammaFactored.RetainedModel
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.PhysicalWindows
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.ContextFactory

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment SharedShort.Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  SieveModel.markedCoefficients retainedLabelCarrier retainedAuxiliaryRoots actualDensityLabels

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x : ℝ}
  (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
  (hNx : N ≤ x) (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v))
  (auxBlock mainBlock a b c HU j : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
  (selection : Finset (Fin (HeathBrown.factors HU j).length)) (Y : ℕ)
  (len : SharedShort.HB.CellLengths N x Y HU j a b box selection)
  (wf : WFBoxGeometry N x (SharedShort.HB.shortExponent x box selection) auxBlock mainBlock c ((2 ^ b : ℕ) : ℝ))
  (hj : 1 ≤ j) (hj4 : j ≤ 4)

 def retainedWindowInputs :
    WindowInputs N x auxBlock mainBlock (2 ^ c) (2 ^ b)
      (rawFirstHeight A e N ((2 : ℝ) ^ a) auxBlock mainBlock (2 ^ c))
      (nativeFirstHeight A e x (SharedShort.HB.shortExponent x box selection) auxBlock mainBlock (2 ^ c)) := by
  exact windowInputs_of_physical A e hN hD hNx hxN auxBlock mainBlock c (2 ^ b) (Nat.two_pow_pos b) wf
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using len.short_lower)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using len.short_upper)
    (show (0 : ℝ) < 2 ^ a by positivity) len.long_ideal_bounds.2

 theorem rawFirstHeight_eq_retained (N : ℝ) (auxBlock mainBlock a c : ℕ) :
    rawFirstHeight A e N ((2 : ℝ) ^ a) auxBlock mainBlock (2 ^ c) =
      SharedShort.retainedFrequencyIndex A e N auxBlock mainBlock a c := by
  simp only [rawFirstHeight, SharedShort.retainedFrequencyIndex, SharedShort.retainedFrequencyBudget,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

 def retainedContext :
    Context A e N x ((2 : ℝ) ^ a) (retainedAux A e N hN auxBlock mainBlock) (retainedWF N) hN
      auxBlock mainBlock (2 ^ c) (2 ^ b)
      (SharedShort.retainedFrequencyIndex A e N auxBlock mainBlock a c)
      (nativeFirstHeight A e x (SharedShort.HB.shortExponent x box selection) auxBlock mainBlock (2 ^ c))
      (hbRawShortColumn HU j b box selection) := by
  let win := retainedWindowInputs A e hN hD hNx hxN auxBlock mainBlock a b c HU j box selection Y len wf
  have ctx := Context.ofWindowInputs A e (retainedAux A e N hN auxBlock mainBlock) (retainedWF N) hN hD
    auxBlock mainBlock (2 ^ c) (2 ^ b) _ _ win (hbRawShortColumn HU j b box selection)
    (retained_beta_norm hN hNx hj hj4 box selection len)
    (retained_beta_support HU j b box selection) (show (0 : ℝ) < 2 ^ a by positivity) len.long_lower
  simpa only [rawFirstHeight_eq_retained A e] using ctx

 def retainedContextScales :
    SharedShort.ContextScales
      (retainedContext A e hN hD hNx hxN auxBlock mainBlock a b c HU j box selection Y len wf hj hj4)
      (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)
      (SharedShort.HB.shortExponent x box selection) (wfRho x mainBlock c) := by
  let win := retainedWindowInputs A e hN hD hNx hxN auxBlock mainBlock a b c HU j box selection Y len wf
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hp := wfRho_powers hx1 mainBlock c
  exact {
    region := wf.region
    aux_power := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (rpow_dyadicLabelExponent hx1 auxBlock).symm
    main_quotient_power := by simpa only [wfMainScale, wfShortScale, Nat.cast_pow, Nat.cast_ofNat] using hp.1.symm
    short_power := by simpa only [wfShortScale, Nat.cast_pow, Nat.cast_ofNat] using hp.2.symm
    raw_short_upper := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using len.short_ideal_upper
    ideal_short_upper := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using len.short_ideal_lower
    product_upper := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using len.product_upper
    height := win.height_model }

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
