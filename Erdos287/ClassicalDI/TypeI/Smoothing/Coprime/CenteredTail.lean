import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.PointCube
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Erdos287.ClassicalDI.TypeI

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem unitWFCoprimeTailPoint_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) (hm : 1 ≤ m) :
    ‖Dispersion.GammaFactored.unitWFCoprimeTailPoint A e N hN f g P T S K D m‖ ≤
      wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
        (SieveModel.markedCoefficients e N hN) f g (Ioc K D) (Icc 1 T) (Icc 1 S) m +
      wfCommonDivisorDensityMass A e N hN f g T S K D := by
  classical
  have hrow (r s : ℕ) :
      ‖∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        if (r * s, aux) ∈ P then Dispersion.GammaFactored.unitLabelPoint A e N hN f s aux r m else 0‖ ≤
      ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        (‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (SieveModel.markedCoefficients e N hN) f s m 1 aux r‖ +
            actualSplitRootDensityMass A e N hN f s aux r) := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro aux ha
    by_cases hp : (r * s, aux) ∈ P
    · rw [ite_eq_left hp]
      exact unitLabelPoint_bound A e N hN f s aux r m hm
    · rw [ite_eq_right hp, norm_zero]
      exact add_nonneg (norm_nonneg _) (actualSplitRootDensityMass_nonneg A e N hN f s aux r)
  unfold Dispersion.GammaFactored.unitWFCoprimeTailPoint
  apply (norm_sum_le _ _).trans
  trans ∑ d ∈ Ioc K D, ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S,
    if d ∣ r ∧ d ∣ s then ‖squarefreeArithmeticFactor g s‖ *
      ((∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        ‖rootColumnCoefficient A (preSieveCutoff sieveDimension) e
          (SieveModel.markedCoefficients e N hN) f s m 1 aux r‖) +
        ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
          actualSplitRootDensityMass A e N hN f s aux r) else 0
  · apply sum_le_sum
    intro d hd
    have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul]
    apply ((mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans_eq (one_mul _)).trans
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro r hr
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro s hs
    by_cases hdiv : d ∣ r ∧ d ∣ s
    · rw [ite_eq_left hdiv, ite_eq_left hdiv, norm_mul]
      have hh := mul_le_mul_of_nonneg_left (hrow r s) (norm_nonneg (squarefreeArithmeticFactor g s))
      simpa only [sum_add_distrib] using hh
    · rw [ite_eq_right hdiv, ite_eq_right hdiv, norm_zero]
  · unfold wfCommonDivisorPointMass wfCommonDivisorDensityMass
    rw [← sum_add_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro d hd
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    split_ifs <;> ring

end

end Erdos287.ClassicalDI.TypeI
