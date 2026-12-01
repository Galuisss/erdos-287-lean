import Erdos287.ClassicalDI.SharedShort.HB.Assembly.CompleteRow
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.GammaBox
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.ShortSupport
import Erdos287.ClassicalDI.Dispersion.GammaFactored.RetainedFactory
import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIRestriction
import Erdos287.ClassicalDI.Dispersion.GammaTypeIIClosure

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment Dispersion.GammaFactored
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
attribute [local irreducible] Dispersion.GammaFactored.actualTypeIIGammaSplit
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

/-- Complete Type II bound on the literal original new-level gamma/HB box. -/
theorem gammaDyadicUnitHBBox_typeII_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (Erdos287.FactorableUpper.codeModulus N)] (L R t : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (u : Erdos287.FactorableUpper.RosserFourierIndex N) (auxBlock mainBlock block : ℕ)
    (hprimeBlock : block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t))
    (hregion : Block (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) auxBlock)
      (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) mainBlock))
    (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j)
    (hII : ¬hbBoxTypeI (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box) :
    ‖Dispersion.gammaDyadicUnitHBBox A e N hN (SieveModel.actualRhoFamilyWeight A e N hN L R u)
      (Dispersion.gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block j box
        (A.primeForm (e (.inl 0)) L) t‖ ≤
      (Erdos287.FactorableUpper.dyadicUpper block : ℝ) *
        Real.exp (-((Real.log (Erdos287.FactorableUpper.dyadicUpper block : ℝ)) ^ (1 / 16 : ℝ)) / 80) +
        N ^ (1 - typeISmoothingExponent / 8) := by
  let x : ℝ := Erdos287.FactorableUpper.dyadicUpper block
  let B := ⌊N ^ (3 / 5 : ℝ)⌋₊
  let P := Native.actualSharedPairCarrier A e N hN auxBlock mainBlock
  let selection := hbBoxOuterSelection (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx := Dispersion.primeDyadicUpper_bounds_M0 A e hD hN hNL hRN htt hprimeBlock
  have hxClose : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 * IntervalMean.v) := by
    convert hx.2 using 1 <;> norm_num [IntervalMean.v]
  have hx0 := hN0.trans_le hx.1
  have hxMarked := Dispersion.primeDyadicUpper_fixed_bound A e hN hRN htt hprimeBlock
  let f := actualTypeIIGammaSplit A e N hN L R u auxBlock mainBlock block j hx.1 hx.2 hregion
    (Ioc (A.primeForm (e (.inl 0)) L) t) hj hj4 box hactive hII
  have hX : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  have hBHB : 0 < A.primeForm (e (.inl 0)) R :=
    (Nat.zero_le R).trans_lt (primeForm_gt_variable A (e (.inl 0)) R)
  have hsup : (Ioc (A.primeForm (e (.inl 0)) L) t).sup id ≤ A.primeForm (e (.inl 0)) R :=
    (Finset.sup_le fun m hm => (mem_Ioc.mp hm).2).trans htt
  have hfactor := factorBoxVectors_mono hsup (mem_filter.mp hactive).1
  have h2 : (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (by norm_num : (2 : ℝ) ≤ 100).trans (Dispersion.hundred_le_omega_power hN)
  have hBHN : ((2 * A.primeForm (e (.inl 0)) R : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
        mul_le_mul h2 (Dispersion.primeForm_endpoint_bounds A hD hN _ hRN) (by positivity) (by positivity)
      _ = N ^ (1 + 2 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast N 3]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hP : P = Dispersion.gammaDyadicPairCarrier e N hN auxBlock mainBlock := by
    exact Native.actualSharedPairCarrier_eq_gamma A e N hN auxBlock mainBlock
  have hPmain : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ) :=
    fun p hp => (actualSharedPairCarrier_bounds_M0 A e hN auxBlock mainBlock p hp).1
  apply gammaDyadicUnitHBBox_typeII_of_rows_M0 A e hD hN L R t hNL hRN htt u auxBlock mainBlock block j
    hprimeBlock (Dispersion.gammaDyadicSigma auxBlock mainBlock block)
    (groupable hregion).1.le hj hj4 box hactive hII f.long f.short f.factorization
  dsimp only
  intro c hc a ha b hb
  rw [← hP, actualWFRow_restrict_typeI A e N hN P hPmain]
  let z := actualWFRow A e N hN P f.long f.short (dyadicSlice (Icc 1 B) c)
    (dyadicSlice (Icc 1 t) a) (retainedWF N) (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊)
    (fun m => (hbBoxLeft (dyadicHBCutoff block) j box selection m : ℂ))
    (fun m => smoothProductWindowCoefficient DICutoff.order (typeILongWidth N t)
      (hbWindowLower (A.primeForm (e (.inl 0)) L) block) (hbWindowUpper t block) m
      (hbRawShortColumn (dyadicHBCutoff block) j b box selection))
  change ‖z‖ ≤ x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40)
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    positivity
  · obtain ⟨d⟩ := retainedSourceDataOfCell A e hN hD auxBlock mainBlock block j a b c
      (A.primeForm (e (.inl 0)) L) t hX hx.1 hxClose hregion hj hj4 box hactive hII
      (SieveModel.actualRhoFamilyWeight A e N hN L R u) f hz
    have hCB : 2 * 2 ^ c ≤ B := by
      apply Nat.le_floor
      have hh := d.first_short_N.trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5))
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh
    have hCeq := dyadicSlice_Icc_full B c (by rw [pow_succ]; omega)
    dsimp only [z]
    rw [hCeq]
    exact actualWFRow_typeII_M0 d f.short f.short_norm rfl hj hj4 (A.primeForm (e (.inl 0)) R)
      hBHB hfactor hBHN hxMarked

theorem typeIIGammaBoxBounds : Dispersion.TypeIIGammaBoxBounds := by
  intro n A e hD N hN inst L R t hNL hRN htt u mainBlock auxBlock block hmain haux hprime hregion
    j hj hj4 box hactive hII
  exact gammaDyadicUnitHBBox_typeII_bound_M0 A e hD hN L R t hNL hRN htt u auxBlock mainBlock block
    hprime hregion j hj hj4 box hactive hII

theorem largeGammaBudget_M0 : Dispersion.LargeGammaBudget :=
  Dispersion.largeGammaBudget_of_typeII_box_bounds typeIIGammaBoxBounds

theorem tailStatement_M0 : TailStatement :=
  Dispersion.tailStatement_of_typeII_box_bounds typeIIGammaBoxBounds

end
end Erdos287.ClassicalDI.SharedShort.HB
