import Erdos287.ClassicalDI.Dispersion.GammaFamily

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Erdos287.FactorableUpper.rosserFamilyCoefficient

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

def gammaCellFour {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block X Y : ℕ) : ℂ :=
  4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 1,
    gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block 1 box X Y) -
  6 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 2,
    gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block 2 box X Y) +
  4 * (∑ box ∈ activeFactorBoxes (Ioc X Y) block 3,
    gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block 3 box X Y) -
      (∑ box ∈ activeFactorBoxes (Ioc X Y) block 4,
    gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block 4 box X Y)

theorem gammaCellFour_sum_smul {ι : Type*} (T : Finset ι) (c : ι → ℂ)
    (w : ι → ArithmeticFunction ℂ) {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ₀ : ℝ) (auxBlock mainBlock block X Y : ℕ) :
    gammaCellFour A e N hN (∑ t ∈ T, c t • w t) σ₀ auxBlock mainBlock block X Y =
      ∑ t ∈ T, c t * gammaCellFour A e N hN (w t) σ₀ auxBlock mainBlock block X Y := by
  unfold gammaCellFour
  simp only [gammaDyadicUnitHBBox_sum_smul]
  have hj (j : ℕ) : (∑ box ∈ activeFactorBoxes (Ioc X Y) block j, ∑ t ∈ T,
      c t * gammaDyadicUnitHBBox A e N hN (w t) σ₀ auxBlock mainBlock block j box X Y) =
      ∑ t ∈ T, c t * ∑ box ∈ activeFactorBoxes (Ioc X Y) block j,
        gammaDyadicUnitHBBox A e N hN (w t) σ₀ auxBlock mainBlock block j box X Y :=
    (sum_weighted_sum_exchange T (activeFactorBoxes (Ioc X Y) block j) c _).symm
  rw [hj 1, hj 2, hj 3, hj 4]
  exact (sum_weighted_four T c _ _ _ _).symm

theorem gammaCellFour_eq_factorable_family {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)]
    (σ₀ : ℝ) (auxBlock mainBlock block X Y : ℕ) :
    gammaCellFour A e N hN (gammaLargeCoefficient A e N hN L R) σ₀ auxBlock mainBlock block X Y =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) t *
        gammaCellFour A e N hN (actualRhoFamilyWeight A e N hN L R t) σ₀ auxBlock mainBlock block X Y := by
  have he : gammaCellFour A e N hN (gammaLargeCoefficient A e N hN L R) σ₀ auxBlock mainBlock block X Y =
      gammaCellFour A e N hN (actualRhoTwoStageCoefficient A e N hN L R) σ₀ auxBlock mainBlock block X Y := by
    unfold gammaCellFour
    simp_rw [gammaDyadicUnitHBBox_gamma_eq_fused]
  rw [he, actualRhoTwoStageCoefficient_family_eq]
  have hh := gammaCellFour_sum_smul univ
    (rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N))
    (actualRhoFamilyWeight A e N hN L R) A e N hN σ₀ auxBlock mainBlock block X Y
  with_reducible
    convert hh using 1

theorem canonicalGammaLargeUnitPrimeError_eq_cells {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) :
    canonicalGammaLargeUnitPrimeError A e N hN L R t =
      ∑ mainBlock ∈ dyadicSlices (largeGammaCarrier N),
      ∑ auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support),
      ∑ block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
        gammaCellFour A e N hN (gammaLargeCoefficient A e N hN L R)
          (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t := by
  rw [canonicalGammaLargeUnitPrimeError_dyadic_labels]
  apply sum_congr rfl
  intro mainBlock hmain
  apply sum_congr rfl
  intro auxBlock haux
  exact gammaDyadicUnitPrefix_HB A e N hN _ auxBlock mainBlock (gammaDyadicSigma auxBlock mainBlock) _ _

theorem canonicalGammaLargeUnitPrimeError_eq_family_cells {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R t : ℕ) [NeZero (codeModulus N)] :
    canonicalGammaLargeUnitPrimeError A e N hN L R t =
      ∑ u : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) u *
      ∑ mainBlock ∈ dyadicSlices (largeGammaCarrier N),
      ∑ auxBlock ∈ dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support),
      ∑ block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
        gammaCellFour A e N hN (actualRhoFamilyWeight A e N hN L R u)
          (gammaDyadicSigma auxBlock mainBlock block) auxBlock mainBlock block (A.primeForm (e (.inl 0)) L) t := by
  rw [canonicalGammaLargeUnitPrimeError_eq_cells]
  simp_rw [gammaCellFour_eq_factorable_family]
  have hh := sum_weighted_sum_exchange (univ : Finset (RosserFourierIndex N))
    (dyadicSlices (largeGammaCarrier N) ×ˢ
      (dyadicSlices (retainedLabelCarrier (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) ×ˢ
      dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t)))
    (rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N))
    (fun u p => gammaCellFour A e N hN (actualRhoFamilyWeight A e N hN L R u)
      (gammaDyadicSigma p.2.1 p.1 p.2.2) p.2.1 p.1 p.2.2 (A.primeForm (e (.inl 0)) L) t)
  simp only [sum_product] at hh
  exact hh.symm

end
end Erdos287.ClassicalDI.Dispersion
