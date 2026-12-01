import Erdos287.ClassicalDI.Dispersion.TypeIGamma
import Erdos287.ClassicalDI.Dispersion.GammaStretchedClosure

namespace Erdos287.ClassicalDI.Dispersion
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus
set_option linter.constructorNameAsVariable false

def TypeIIGammaBoxBounds : Prop :=
  ∀ {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (L R t : ℕ), N ≤ L → (R : ℝ) ≤ 40 * N → t ≤ A.primeForm (e (.inl 0)) R →
    ∀ (u : RosserFourierIndex N) (mainBlock auxBlock block : ℕ),
      mainBlock ∈ dyadicSlices (largeGammaCarrier N) →
      auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) →
      block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t) →
      Block (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) auxBlock)
        (dyadicLabelExponent (Erdos287.FactorableUpper.dyadicUpper block) mainBlock) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ 4 →
      ∀ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block j,
        ¬hbBoxTypeI (gammaDyadicSigma auxBlock mainBlock block) block j box →
        ‖gammaDyadicUnitHBBox A e N hN (actualRhoFamilyWeight A e N hN L R u)
          (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block j box
            (A.primeForm (e (.inl 0)) L) t‖ ≤
          (Erdos287.FactorableUpper.dyadicUpper block : ℝ) *
            Real.exp (-((Real.log (Erdos287.FactorableUpper.dyadicUpper block : ℝ)) ^ (1 / 16 : ℝ)) / 80) +
            N ^ (1 - typeISmoothingExponent / 8)

 theorem spectralGammaBoxBounds_of_typeII (hII : TypeIIGammaBoxBounds) : SpectralGammaBoxBounds := by
  intro n A e hD N hN inst L R t hNL hRN htt u mainBlock auxBlock block hmain haux hb hregion
    j hj hj4 box hactive
  classical
  by_cases hI : hbBoxTypeI (gammaDyadicSigma auxBlock mainBlock block) block j box
  · rw [ite_eq_left hI]
    exact gammaDyadicUnitHBBox_typeI_bound_M0 A e hD N hN L R t hNL hRN htt u mainBlock auxBlock block
      hb hregion j hj hj4 box hactive hI
  · rw [ite_eq_right hI]
    exact hII A e hD N hN L R t hNL hRN htt u mainBlock auxBlock block hmain haux hb hregion
      j hj hj4 box hactive hI

 theorem largeGammaBudget_of_typeII_box_bounds (hII : TypeIIGammaBoxBounds) : LargeGammaBudget :=
  largeGammaBudget_of_spectral_box_bounds (spectralGammaBoxBounds_of_typeII hII)

 theorem tailStatement_of_typeII_box_bounds (hII : TypeIIGammaBoxBounds) : TailStatement :=
  tailStatement_of_largeGammaBudget (largeGammaBudget_of_typeII_box_bounds hII)

end
end Erdos287.ClassicalDI.Dispersion
