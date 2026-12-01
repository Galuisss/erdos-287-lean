import Erdos287.ClassicalDI.Dispersion.GammaFactored.RetainedContext

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment SharedShort.Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  SieveModel.markedCoefficients retainedLabelCarrier retainedAuxiliaryRoots actualDensityLabels

/-- Original raw physical lengths and the actual WF region fill every retained-source field. -/
theorem retainedSourceDataOfLengths {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hNx : N ≤ x) (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v))
    (auxBlock mainBlock a b c HU j : ℕ) (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length)) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (X Y windowBlock : ℕ) (hX : 0 < X) (hPrime : windowBlock ∈ dyadicSlices (Ioc X Y))
    (len : SharedShort.HB.CellLengths N x Y HU j a b box selection)
    (wf : WFBoxGeometry N x (SharedShort.HB.shortExponent x box selection) auxBlock mainBlock c ((2 ^ b : ℕ) : ℝ))
    (hj : 1 ≤ j) (hj4 : j ≤ 4) :
    Nonempty (RetainedCellData A e N x hN auxBlock mainBlock a b c HU j box selection f X Y windowBlock) := by
  classical
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hwindow := retained_window_bounds X Y windowBlock hX hPrime
  have hc := retained_first_caps hN hNx hxN auxBlock mainBlock c wf
  have hs8 : (8 : ℝ) ≤ 2 ^ c := by simpa only [wfShortScale] using wf.short_ge_eight
  have hsep : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ b * N ^ (-DispersionExponents.tau) := by
    simpa only [wfShortScale, Nat.cast_pow, Nat.cast_ofNat, DispersionExponents.tau] using wf.short_separation
  have hshort := typeII_short_box_geometry hN1 (show (0 : ℝ) < 2 ^ c by positivity)
    (show (0 : ℝ) ≤ 2 ^ b by positivity) le_rfl hsep
  let del := SharedShort.HB.deletionGeometry_of_cellLengths A e hD hN hxN len hs8 hshort.1 hshort.2
  let ctx := retainedContext A e hN hD hNx hxN auxBlock mainBlock a b c HU j box selection Y len wf hj hj4
  let ideal := retainedContextScales A e hN hD hNx hxN auxBlock mainBlock a b c HU j box selection Y len wf hj hj4
  refine ⟨{
    sourceHeight := nativeFirstHeight A e x (SharedShort.HB.shortExponent x box selection) auxBlock mainBlock (2 ^ c)
    context := ctx
    ideal := ideal
    lengths := len
    N_close := hxN
    f_norm := hf
    aux_support := retainedAux_support A e hN auxBlock mainBlock
    wf_support := retainedWF_support N
    main_N := fun p hp => (SharedShort.HB.actualSharedPairCarrier_bounds_M0 A e hN auxBlock mainBlock p hp).1
    first_aux_N := hc.1
    first_main_N := hc.2.1
    first_short_N := hc.2.2
    physical_pos := hwindow.1
    left_pos := by exact_mod_cast hwindow.2.1
    right_pos := by exact_mod_cast hwindow.2.2.1
    window_order := by exact_mod_cast hwindow.2.2.2.1
    window_ratio := by exact_mod_cast hwindow.2.2.2.2.1
    window_cap := by exact_mod_cast hwindow.2.2.2.2.2
    modulusBlock := SharedShort.HB.lcmDyadicIndex N
    short_eight := hs8
    cross_long := del.short_long
    cross_modulus := del.short_lcm
    short_below_hb := del.short_order
    separation := del.separation
    long_product := del.product_long
    modulus_product := del.product_lcm
    slope_below_short := del.slope_short
    active_period := ?_ }⟩
  intro s hs i z hi hz
  exact SharedShort.HB.actualPairCarrierRootWeight_lcm_dyadic_M0 A e hD hN
    (SharedShort.Native.actualSharedPairCarrier A e N hN auxBlock mainBlock)
    (SharedShort.HB.actualSharedPairCarrier_bounds_M0 A e hN auxBlock mainBlock) f i z hi hz

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
