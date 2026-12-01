import Erdos287.ClassicalDI.SharedShort.HB.Assembly.GammaSmoothing
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Box

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Actual original gamma/HB assembly consumes the same original canonical rows. -/
theorem gammaDyadicUnitHBBox_typeII_of_rows_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (Erdos287.FactorableUpper.codeModulus N)] (L R t : ℕ)
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (u : Erdos287.FactorableUpper.RosserFourierIndex N) (auxBlock mainBlock block j : ℕ)
    (hblock : block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t))
    (sigma : ℝ) (hsigma : 7 / 24 ≤ sigma) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j)
    (hII : ¬hbBoxTypeI sigma block j box) (f g : ArithmeticFunction ℂ)
    (hfg : SieveModel.actualRhoFamilyWeight A e N hN L R u = f * g)
    (hrows : let B := ⌊N ^ (3 / 5 : ℝ)⌋₊
      let P := Dispersion.gammaDyadicPairCarrier e N hN auxBlock mainBlock
      ∀ c ∈ dyadicSlices (Icc 1 B), ∀ a ∈ dyadicSlices (Icc 1 t), ∀ b ∈ dyadicSlices (Icc 1 t),
        ‖actualWFRow A e N hN P f g (dyadicSlice (Icc 1 B) c) (dyadicSlice (Icc 1 t) a)
          (Icc 1 B) (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊)
          (fun m => (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection sigma block j box) m : ℂ))
          (fun m => smoothProductWindowCoefficient DICutoff.order (typeILongWidth N t)
            (hbWindowLower (A.primeForm (e (.inl 0)) L) block) (hbWindowUpper t block) m
            (hbRawShortColumn (dyadicHBCutoff block) j b box (hbBoxOuterSelection sigma block j box)))‖ ≤
          (Erdos287.FactorableUpper.dyadicUpper block : ℝ) *
            Real.exp (-((Real.log (Erdos287.FactorableUpper.dyadicUpper block : ℝ)) ^ (1 / 16 : ℝ)) / 40)) :
    ‖Dispersion.gammaDyadicUnitHBBox A e N hN (SieveModel.actualRhoFamilyWeight A e N hN L R u)
      sigma auxBlock mainBlock block j box (A.primeForm (e (.inl 0)) L) t‖ ≤
      (Erdos287.FactorableUpper.dyadicUpper block : ℝ) *
        Real.exp (-((Real.log (Erdos287.FactorableUpper.dyadicUpper block : ℝ)) ^ (1 / 16 : ℝ)) / 80) +
        N ^ (1 - typeISmoothingExponent / 8) := by
  let B := ⌊N ^ (3 / 5 : ℝ)⌋₊
  let P := Dispersion.gammaDyadicPairCarrier e N hN auxBlock mainBlock
  let x : ℝ := Erdos287.FactorableUpper.dyadicUpper block
  let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  let smooth := productSmooth A e N hN1 (SieveModel.actualRhoFamilyWeight A e N hN L R u) P
    sigma block j box DICutoff.order (typeILongWidth N t) (A.primeForm (e (.inl 0)) L) t
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1le := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx := Dispersion.primeDyadicUpper_bounds_M0 A e hD hN hNL hRN htt hblock
  have hB : ∀ q ∈ dyadicSlice (Dispersion.largeGammaCarrier N) mainBlock, q ≤ B := by
    intro q hq
    apply Nat.le_floor
    exact (Dispersion.largeGammaCarrier_bounds hN0 (mem_filter.mp hq).1).2.trans
      (Real.rpow_le_rpow_of_exponent_le hN1le (by norm_num [bs, δ]))
  have hBN : (B : ℝ) ≤ N ^ (10 : ℕ) :=
    (Nat.floor_le (Real.rpow_nonneg hN0.le _)).trans (by
      rw [← Real.rpow_natCast N 10]
      exact Real.rpow_le_rpow_of_exponent_le hN1le (by norm_num))
  have htN : (t : ℝ) ≤ N ^ (10 : ℕ) :=
    (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast htt).trans
      ((Dispersion.primeForm_endpoint_bounds A hD hN _ hRN).trans (by
        rw [← Real.rpow_natCast N 10]
        exact Real.rpow_le_rpow_of_exponent_le hN1le (by norm_num)))
  obtain ⟨m, hm, hactive⟩ := (mem_filter.mp hbox).2
  have hm0 : 0 < m := by have := (mem_Ioc.mp (mem_filter.mp hm).1).1; omega
  have ht0 : 0 < t := hm0.trans_le (mem_Ioc.mp (mem_filter.mp hm).1).2
  have hsmooth : ‖smooth‖ ≤ x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 80) := by
    dsimp only [smooth]
    rw [hfg]
    apply productSmooth_norm_of_rows_M0 A e N hN f g sigma auxBlock mainBlock block j box
      (A.primeForm (e (.inl 0)) L) t B DICutoff.order (typeILongWidth N t)
      (typeILongWidth_pos hN0 ht0) hB hBN htN x hx.1
    exact hrows
  have herror : ‖Dispersion.gammaDyadicUnitHBBox A e N hN (SieveModel.actualRhoFamilyWeight A e N hN L R u)
      sigma auxBlock mainBlock block j box (A.primeForm (e (.inl 0)) L) t - smooth‖ ≤
      N ^ (1 - typeISmoothingExponent / 2) := by
    exact gammaDyadicUnitHBBox_product_smoothing_M0 A e hD hN L R t hNL hRN htt u auxBlock mainBlock
      block j hblock sigma hsigma hj hj4 box hbox hII DICutoff.order
  have htriangle : ‖Dispersion.gammaDyadicUnitHBBox A e N hN (SieveModel.actualRhoFamilyWeight A e N hN L R u)
      sigma auxBlock mainBlock block j box (A.primeForm (e (.inl 0)) L) t‖ ≤ ‖smooth‖ +
      ‖Dispersion.gammaDyadicUnitHBBox A e N hN (SieveModel.actualRhoFamilyWeight A e N hN L R u)
        sigma auxBlock mainBlock block j box (A.primeForm (e (.inl 0)) L) t - smooth‖ := by
    calc
      _ = ‖smooth + (Dispersion.gammaDyadicUnitHBBox A e N hN (SieveModel.actualRhoFamilyWeight A e N hN L R u)
        sigma auxBlock mainBlock block j box (A.primeForm (e (.inl 0)) L) t - smooth)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  exact (htriangle.trans (add_le_add hsmooth herror)).trans
    (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hN1le (by norm_num [typeISmoothingExponent])))

end
end Erdos287.ClassicalDI.SharedShort.HB
