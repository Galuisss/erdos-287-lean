import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIData
import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIBounds
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Exponent

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
set_option linter.constructorNameAsVariable false
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  SieveModel.markedCoefficients actualDensityLabels retainedAuxiliaryRoots

 def typeIIBoxNu (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) : ℝ :=
  SharedShort.HB.shortExponent (Erdos287.FactorableUpper.dyadicUpper block) box
    (hbBoxOuterSelection (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box)

 theorem typeIIBoxNu_bounds_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock block j : ℕ) (hNx : N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hblock : Block (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) auxBlock)
      (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) mainBlock))
    (Prime : Finset ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes Prime block j)
    (hII : ¬hbBoxTypeI (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box) :
    1 - 3 * Dispersion.gammaDyadicSigma auxBlock mainBlock block - Payment.dyadicSlack ≤
        typeIIBoxNu auxBlock mainBlock block j box ∧
      typeIIBoxNu auxBlock mainBlock block j box ≤ 1 / 4 + Payment.dyadicSlack := by
  exact SharedShort.HB.shortExponent_typeII_bounds_M0 hblock (hN.trans hNx) hj hj4 box hactive hII

 def actualTypeIIGammaSplit {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    [NeZero (Erdos287.FactorableUpper.codeModulus N)]
    (u : Erdos287.FactorableUpper.RosserFourierIndex N)
    (auxBlock mainBlock block j : ℕ)
    (hNx : N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hxN : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18))
    (hblock : Block (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) auxBlock)
      (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) mainBlock))
    (Prime : Finset ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes Prime block j)
    (hII : ¬hbBoxTypeI (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box) :
    SplitData (Erdos287.FactorableUpper.dyadicUpper block)
      (typeIIBoxNu auxBlock mainBlock block j box - τ) (SieveModel.actualRhoFamilyWeight A e N hN L R u) := by
  have hν := typeIIBoxNu_bounds_M0 hN auxBlock mainBlock block j hNx hblock Prime hj hj4 box hactive hII
  have hs := SharedShort.HB.short_split_exponent_bounds hblock hν.1 hν.2
  exact actualGammaSplit A e N hN L R u _ _ hNx hxN hs.1 hs.2

 theorem actual_typeII_wf_geometry_of_nonzero_row {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock block j c : ℕ)
    (hNx : N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hblock : Block (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) auxBlock)
      (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) mainBlock))
    (Prime : Finset ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes Prime block j)
    (hII : ¬hbBoxTypeI (Dispersion.gammaDyadicSigma auxBlock mainBlock block) block j box)
    (hV0 : 0 ≤ V) (hV : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ^
      typeIIBoxNu auxBlock mainBlock block j box ≤ 2 * V)
    (w : ArithmeticFunction ℂ)
    (f : SplitData (Erdos287.FactorableUpper.dyadicUpper block)
      (typeIIBoxNu auxBlock mainBlock block j box - τ) w)
    (C U T Vcol : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ)
    (hC : C ⊆ Ico (2 ^ c) (2 * 2 ^ c))
    (hrow : SharedShort.actualWFRow A e N hN (gammaDyadicPairCarrier e N hN auxBlock mainBlock)
      f.long f.short C U T Vcol α β ≠ 0) :
    WFBoxGeometry N (Erdos287.FactorableUpper.dyadicUpper block)
      (typeIIBoxNu auxBlock mainBlock block j box) auxBlock mainBlock c V := by
  have hν := typeIIBoxNu_bounds_M0 hN auxBlock mainBlock block j hNx hblock Prime hj hj4 box hactive hII
  exact wfBoxGeometry_of_nonzero_row A e hN hNx auxBlock mainBlock c hV0 hblock hν.1 hν.2 hV
    w f C U T Vcol α β hC hrow

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
