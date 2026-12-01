import Erdos287.RootDistributionReduction.RetainedCanonicalPsi
import Erdos287.RootDistributionReduction.SmoothLabelSupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

theorem retainedCRTLabelCoefficient_as_column {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q m aux : ℕ) :
    (retainedCRTLabelCoefficient A U e lam q m aux : ℂ) =
      rootColumnCoefficient A U e lam 1 q 1 m aux 1 := by
  classical
  have hs : Squarefree (1 : ℕ) := by simp
  simp only [rootColumnCoefficient, one_mul, squarefreeArithmeticFactor_apply, hs, ite_true,
    ArithmeticFunction.one_apply, ite_true, mul_one]

theorem finite_density_center {α : Type*} (S : Finset α) (C A : α → ℝ) (X D : ℝ) :
    (∑ a ∈ S, C a * A a) = (∑ a ∈ S, C a * (A a - X / D)) + X * ∑ a ∈ S, C a / D := by
  simp only [mul_sub, sum_sub_distrib, div_eq_mul_inv, mul_sum]
  have hterm (a : α) : C a * (X * D⁻¹) = X * (C a * D⁻¹) := by ring
  simp only [hterm]
  ring

attribute [local irreducible] sieveDimension M26

theorem actual_retainedCRTLabelCoefficient_good {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (q m aux : ℕ) (hm : 1 ≤ m)
    (hc : retainedCRTLabelCoefficient A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) q m aux ≠ 0) :
    actualPoissonLabelGood A e N 1 aux q := by
  have hc' : rootColumnCoefficient A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) 1 q 1 m aux 1 ≠ 0 := by
    rw [← retainedCRTLabelCoefficient_as_column]
    exact Complex.ofReal_ne_zero.mpr hc
  have hh := actual_rootColumnCoefficient_label_good A e hN 1 q 1 m aux 1 (by simpa only [one_mul] using hm) hc'
  simpa only [actualPoissonLabelGood, mul_one, one_mul] using hh

theorem actual_retainedLabelWindow_eq_zero_of_bad {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (q aux L R : ℕ)
    (hbad : ¬actualPoissonLabelGood A e N 1 aux q) :
    retainedLabelMangoldtWindow A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) q aux L R = 0 := by
  unfold retainedLabelMangoldtWindow
  apply sum_eq_zero
  intro m hm
  have hm0 : 1 ≤ m := Nat.zero_le L |>.trans_lt (mem_Ioc.mp hm).1
  have hz : retainedCRTLabelCoefficient A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) q m aux = 0 := by
    by_contra hc
    exact hbad (actual_retainedCRTLabelCoefficient_good A e hN q m aux hm0 hc)
  rw [hz, mul_zero]

end

end Erdos287.PairPrimeMoment
