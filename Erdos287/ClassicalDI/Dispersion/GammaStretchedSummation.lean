import Erdos287.ClassicalDI.Dispersion.GammaStretchedBounds
import Erdos287.ClassicalDI.Dispersion.GammaSummation

namespace Erdos287.ClassicalDI.Dispersion
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  rosserFamilyCoefficient codeModulus
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

theorem canonicalGamma_prefix_stretched_bound (hbox : SpectralGammaBoxBounds) {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (L R t : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 40 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R) :
    ‖canonicalGammaLargeUnitPrimeError A e N hN L R t‖ ≤ (200 * A.modulus * N) * Real.exp (-((Real.log N) ^ (1 / 100 : ℝ)) / 4) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let Main := dyadicSlices (largeGammaCarrier N)
  let Aux := dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
  let Prime := dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t)
  let w : ℕ → ℕ → ℕ → ℝ := fun _ _ block =>
    1 + GammaCount.hbAbsoluteMass (Ioc (A.primeForm (e (.inl 0)) L) t) block
  let E := (200 * A.modulus * N) * Real.exp (-((Real.log N) ^ (1 / 30 : ℝ)) / 4)
  have hF (u : RosserFourierIndex N) (_hu : u ∈ (univ : Finset (RosserFourierIndex N)))
      (mainBlock : ℕ) (hm : mainBlock ∈ Main) (auxBlock : ℕ) (ha : auxBlock ∈ Aux)
      (block : ℕ) (hb : block ∈ Prime) :
      ‖gammaCellFour A e N hN (actualRhoFamilyWeight A e N hN L R u)
        (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t‖ ≤
          w mainBlock auxBlock block * E := by
    have hh := gamma_family_cell_stretched_bound hbox A e hD N hN L R t hNL hRN htt u mainBlock auxBlock block hm ha hb
    simpa only [w, E, mul_assoc] using hh
  have hsum := finite_family_triple_norm_le (univ : Finset (RosserFourierIndex N)) Main Aux Prime
    (rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N))
    (fun u mainBlock auxBlock block => gammaCellFour A e N hN (actualRhoFamilyWeight A e N hN L R u)
      (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t)
    w E hF
  rw [canonicalGammaLargeUnitPrimeError_eq_family_cells]
  apply hsum.trans
  have hmass := actual_gamma_index_mass_stretched A e hD hN L R t hRN htt
  calc
    _ ≤ Real.exp (12 * (Real.log N) ^ (1 / 100 : ℝ)) * E :=
      mul_le_mul_of_nonneg_right hmass (by dsimp [E]; positivity)
    _ = (200 * A.modulus * N) * (Real.exp (12 * (Real.log N) ^ (1 / 100 : ℝ)) *
        Real.exp (-((Real.log N) ^ (1 / 30 : ℝ)) / 4)) := by dsimp [E]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Threshold.typeI_box_family_payment (Threshold.log_ge_two_pow_thousand hN)) (by positivity)

end
end Erdos287.ClassicalDI.Dispersion
