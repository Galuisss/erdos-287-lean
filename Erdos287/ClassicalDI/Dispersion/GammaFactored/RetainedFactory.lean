import Erdos287.ClassicalDI.Dispersion.GammaFactored.RetainedBuild

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  SieveModel.markedCoefficients retainedLabelCarrier retainedAuxiliaryRoots actualDensityLabels

/-- The original nonzero canonical gamma/HB cell constructs the complete retained source data. -/
theorem retainedSourceDataOfCell {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (auxBlock mainBlock block j a b c X Y : ℕ) (hX : N ≤ X)
    (hNx : N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hxN : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 * IntervalMean.v))
    (hblock : Block (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) auxBlock)
      (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) mainBlock))
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes (Ioc X Y) block j)
    (hII : ¬hbBoxTypeI (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box)
    (w : ArithmeticFunction ℂ)
    (f : SplitData (Erdos287.FactorableUpper.dyadicUpper block)
      (typeIIBoxNu auxBlock mainBlock block j box - τ) w)
    (hrow : SharedShort.actualWFRow A e N hN
      (SharedShort.Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) f.long f.short
      (dyadicSlice (Icc 1 ⌊N ^ (3 / 5 : ℝ)⌋₊) c) (dyadicSlice (Icc 1 Y) a) (retainedWF N)
      (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊)
      (fun u => (hbBoxLeft (dyadicHBCutoff block) j box
        (hbBoxOuterSelection (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box) u : ℂ))
      (fun u => smoothProductWindowCoefficient DICutoff.order (typeILongWidth N Y)
        (hbWindowLower X block) (hbWindowUpper Y block) u
        (hbRawShortColumn (dyadicHBCutoff block) j b box
          (hbBoxOuterSelection (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box))) ≠ 0) :
    Nonempty (RetainedCellData A e N (Erdos287.FactorableUpper.dyadicUpper block) hN
      auxBlock mainBlock a b c (dyadicHBCutoff block) j box
      (hbBoxOuterSelection (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box) f.long X Y block) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hX0 : 0 < X := by exact_mod_cast hN0.trans_le hX
  obtain ⟨m, hm, hn⟩ := (mem_filter.mp hactive).2
  have hprimeBlock : block ∈ dyadicSlices (Ioc X Y) :=
    mem_image.mpr ⟨m, (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
  have hw := retained_window_bounds X Y block hX0 hprimeBlock
  obtain ⟨len⟩ := SharedShort.HB.nonempty_cellLengths_of_nonzero A e hN
    (SharedShort.Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) f.long f.short
    _ (retainedWF N) X Y block j a b hX hNx hxN hblock hj hj4 box hactive hII
    DICutoff.order (typeILongWidth_pos hN0 hw.1) hrow
  have hC : dyadicSlice (Icc 1 ⌊N ^ (3 / 5 : ℝ)⌋₊) c ⊆ Ico (2 ^ c) (2 * 2 ^ c) := by
    intro s hs
    have hb := dyadicSlice_positive_bounds _ hs (mem_Icc.mp (mem_filter.mp hs).1).1
    exact mem_Ico.mpr ⟨hb.1, by simpa only [pow_succ, mul_comm] using hb.2⟩
  have hrowGamma := hrow
  rw [SharedShort.Native.actualSharedPairCarrier_eq_gamma] at hrowGamma
  have hV : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^ typeIIBoxNu auxBlock mainBlock block j box ≤
      2 * ((2 ^ b : ℕ) : ℝ) := by
    simpa only [typeIIBoxNu, Dispersion.gammaDyadicSigma, Nat.cast_pow, Nat.cast_ofNat] using len.short_ideal_lower
  have wf := actual_typeII_wf_geometry_of_nonzero_row A e hN auxBlock mainBlock block j c hNx hblock
    (Ioc X Y) hj hj4 box hactive hII (show (0 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) from Nat.cast_nonneg _) hV
    w f _ _ (retainedWF N) _ _ _ hC hrowGamma
  exact retainedSourceDataOfLengths A e hN hD hNx hxN auxBlock mainBlock a b c
    (dyadicHBCutoff block) j box _ f.long f.long_norm X Y block hX0 hprimeBlock len wf hj hj4

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
