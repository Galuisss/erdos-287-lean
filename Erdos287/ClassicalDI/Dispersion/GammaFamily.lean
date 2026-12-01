import Erdos287.ClassicalDI.Dispersion.GammaLinearity

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Erdos287.FactorableUpper.rosserFamilyCoefficient

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 2048

theorem actualUnitRootHBBox_congr_coefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (q aux : ℕ) (hfg : f q = g q) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    actualUnitRootHBBox A e N hN f q aux σ₀ block j box X Y =
      actualUnitRootHBBox A e N hN g q aux σ₀ block j box X Y := by
  simp only [actualUnitRootHBBox_eq_factor, squarefreeArithmeticFactor_apply, hfg]

theorem gammaDyadicUnitHBBox_congr_coefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ)
    (hfg : ∀ q ∈ dyadicSlice (largeGammaCarrier N) mainBlock, f q = g q) :
    gammaDyadicUnitHBBox A e N hN f σ₀ auxBlock mainBlock block j box X Y =
      gammaDyadicUnitHBBox A e N hN g σ₀ auxBlock mainBlock block j box X Y := by
  unfold gammaDyadicUnitHBBox
  apply sum_congr rfl
  intro aux haux
  apply sum_congr rfl
  intro q hq
  exact actualUnitRootHBBox_congr_coefficient A e N _ f g q aux (hfg q hq) _ _ _ _ _ _

theorem gammaDyadicUnitHBBox_gamma_eq_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaDyadicUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ₀ auxBlock mainBlock block j box X Y =
      gammaDyadicUnitHBBox A e N hN (actualRhoTwoStageCoefficient A e N hN L R) σ₀ auxBlock mainBlock block j box X Y := by
  apply gammaDyadicUnitHBBox_congr_coefficient
  intro q hq
  have hl := (mem_filter.mp (mem_filter.mp hq).1).2
  change (if ⌊N ^ (49 / 100 : ℝ)⌋₊ < q then actualRhoTwoStageCoefficient A e N hN L R q else 0) = _
  exact ite_eq_left hl

theorem gammaDyadicUnitHBBox_eq_factorable_family {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)] (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y : ℕ) :
    gammaDyadicUnitHBBox A e N hN (gammaLargeCoefficient A e N hN L R) σ₀ auxBlock mainBlock block j box X Y =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N) t *
        gammaDyadicUnitHBBox A e N hN (actualRhoFamilyWeight A e N hN L R t) σ₀ auxBlock mainBlock block j box X Y := by
  rw [gammaDyadicUnitHBBox_gamma_eq_fused, actualRhoTwoStageCoefficient_family_eq]
  have hh := gammaDyadicUnitHBBox_sum_smul univ
    (rosserFamilyCoefficient (N := N) (SieveModel.largeSieveLevel N))
    (actualRhoFamilyWeight A e N hN L R) A e N hN σ₀ auxBlock mainBlock block j box X Y
  with_reducible
    convert hh using 1

end
end Erdos287.ClassicalDI.Dispersion
