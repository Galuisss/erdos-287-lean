import Erdos287.ClassicalDI.SharedShort.HB.Smoothing
import Erdos287.ClassicalDI.Dispersion.GammaFactored.HBTransport
import Erdos287.ClassicalDI.FactorableUpper.Norm
import Erdos287.RootDistributionReduction.TypeIISharedShort.Smoothing.ShortGeometry

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Product smoothing of the literal original Type II gamma/HB box, on the new coefficients. -/
theorem gammaDyadicUnitHBBox_product_smoothing_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (Erdos287.FactorableUpper.codeModulus N)] (L R t : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (u : Erdos287.FactorableUpper.RosserFourierIndex N) (auxBlock mainBlock block j : ℕ)
    (hblock : block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t))
    (sigma : ℝ) (hsigma : 7 / 24 ≤ sigma) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j)
    (hII : ¬hbBoxTypeI sigma block j box) (r : ℕ) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let P := dyadicSlice (Dispersion.largeGammaCarrier N) mainBlock ×ˢ
      dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support) auxBlock
    ‖Dispersion.gammaDyadicUnitHBBox A e N hN (SieveModel.actualRhoFamilyWeight A e N hN L R u)
      sigma auxBlock mainBlock block j box (A.primeForm (e (.inl 0)) L) t -
      productSmooth A e N hN1 (SieveModel.actualRhoFamilyWeight A e N hN L R u) P sigma block j box r
        (typeILongWidth N t) (A.primeForm (e (.inl 0)) L) t‖ ≤
      N ^ (1 - typeISmoothingExponent / 2) := by
  intro hN1 P
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1le := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hH : 2 * 10 ^ 18 + 13 + 1 ≤ sieveDimension :=
    ((by norm_num [rootControlExponent] : 2 * 10 ^ 18 + 13 + 1 ≤ 2 * rootControlExponent).trans
      rootControlExponent_bound).trans Threshold.dimension_ge_legacy
  have hmain : ∀ q ∈ Dispersion.largeGammaCarrier N, 0 < q ∧ (q : ℝ) ≤ N := by
    intro q hq
    have hh := Dispersion.largeGammaCarrier_bounds hN0 hq
    exact ⟨hh.1, hh.2.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1le
        (by norm_num [bs, δ] : bs + 4 * δ ^ 2 ≤ 1))⟩
  have hP : P ⊆ Dispersion.largeGammaCarrier N ×ˢ
      retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support := by
    intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hp).1).1, (mem_filter.mp (mem_product.mp hp).2).1⟩
  obtain ⟨m, hm, hactive⟩ := (mem_filter.mp hbox).2
  have hm0 : 0 < m := by have := (mem_Ioc.mp (mem_filter.mp hm).1).1; omega
  have ht0 : 0 < t := hm0.trans_le (mem_Ioc.mp (mem_filter.mp hm).1).2
  have hsup : (Ioc (A.primeForm (e (.inl 0)) L) t).sup id ≤ A.primeForm (e (.inl 0)) R :=
    (Finset.sup_le fun q hq => (mem_Ioc.mp hq).2).trans htt
  have hfactor := factorBoxVectors_mono hsup (mem_filter.mp hbox).1
  have hx := Dispersion.primeDyadicUpper_bounds_M0 A e hD hN hNL hRN htt hblock
  have hshort := typeIISharedHBShortUpper_M26 (Threshold.legacy_quarter_le hN) hsigma hj hj4 box hbox hII hx.2
  rw [Dispersion.GammaFactored.gammaDyadicUnitHBBox_eq_pairBox]
  exact productSmoothing_power_M0 A e hD hN (SieveModel.actualRhoFamilyWeight A e N hN L R u)
    (ClassicalDI.FactorableUpper.actualRhoFamilyWeight_norm A e N hN L R u) hH (by norm_num)
    (Dispersion.largeGammaCarrier N) hmain P hP R _ t hRN ht0 htt
    (Dispersion.primeForm_endpoint_bounds A hD hN _ hRN) sigma block j hj hj4 box hfactor r hshort

end
end Erdos287.ClassicalDI.SharedShort.HB
