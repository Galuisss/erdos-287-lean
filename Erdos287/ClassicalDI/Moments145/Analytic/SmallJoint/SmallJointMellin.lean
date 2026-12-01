import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallJoint
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.SinglePrimeMoment.SmallJointWeight
import Erdos287.SinglePrimeMoment.SmallEulerSupport

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory Filter KernelData.Coefficients ZeroMomentMellin

local instance smallJointMellinDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def projectSmallDivisor {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (d : Fin k → ℕ) : (Fin n → ℕ) × ℕ :=
  (fun r ↦ d (e (.inr r)), d (e (.inl 1)))

theorem extend_projectSmallDivisor {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (d : Fin k → ℕ)
    (hd : d (e (.inl 0)) = 1) : extendSmallDivisor e (projectSmallDivisor e d) = d := by
  funext i
  obtain ⟨u, rfl⟩ := e.surjective i
  rcases u with b | r
  · fin_cases b
    · simpa [extendSmallDivisor, projectSmallDivisor] using hd.symm
    · simp [projectSmallDivisor]
  · simp [projectSmallDivisor]

theorem jointSmallCoefficients_apply {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (d : Fin k → ℕ) :
    jointSmallCoefficients e W y h δ a N hh ha hN d =
      if d (e (.inl 0)) = 1 then markedSmallCoefficients e W y h δ a N hh ha hN (projectSmallDivisor e d) else 0 := by
  by_cases hd : d (e (.inl 0)) = 1
  · rw [ite_eq_left hd]
    calc
      _ = jointSmallCoefficients e W y h δ a N hh ha hN (extendSmallDivisor e (projectSmallDivisor e d)) :=
        congrArg _ (extend_projectSmallDivisor e d hd).symm
      _ = _ := Finsupp.mapDomain_apply_of_injective (extendSmallDivisor_injective e)
        (markedSmallCoefficients e W y h δ a N hh ha hN) (projectSmallDivisor e d)
  · rw [ite_eq_right hd]
    apply Finsupp.notMem_support_iff.mp
    intro hs
    rw [jointSmallCoefficients_support] at hs
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hs
    exact hd (hx ▸ extendSmallDivisor_first e x)

def jointCoefficientMellinIntegrand {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (d : Fin k → ℕ) (z : (Fin k → ℝ) × ℝ) : ℂ :=
  if d (e (.inl 0)) = 1 then markedSmallMellinIntegrand e W y h δ a N (projectSmallDivisor e d) z else 0

theorem jointCoefficientMellinIntegrand_integrable {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (δ N : ℝ) (d : Fin k → ℕ) :
    Integrable (jointCoefficientMellinIntegrand e W y h δ a N d) := by
  by_cases hd : d (e (.inl 0)) = 1
  · have heq : jointCoefficientMellinIntegrand e W y h δ a N d =
        markedSmallMellinIntegrand e W y h δ a N (projectSmallDivisor e d) := by
      funext z
      exact ite_eq_left hd
    rw [heq]
    exact markedSmallMellinIntegrand_integrable e W y hh ha δ N (projectSmallDivisor e d)
  · have heq : jointCoefficientMellinIntegrand e W y h δ a N d = 0 := by
      funext z
      exact ite_eq_right hd
    rw [heq]
    exact integrable_zero _ _ _

theorem jointSmallCoefficients_mellin_inverse {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    {h δ a N : ℝ} (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (d : Fin k → ℕ) :
    (jointSmallCoefficients e W y h δ a N hh ha hN d : ℂ) = ∫ z, jointCoefficientMellinIntegrand e W y h δ a N d z := by
  rw [jointSmallCoefficients_apply]
  by_cases hd : d (e (.inl 0)) = 1
  · simp only [ite_eq_left hd, jointCoefficientMellinIntegrand]
    exact markedSmallCoefficients_mellin_inverse e W y hh ha hN (projectSmallDivisor e d)
  · simp [jointCoefficientMellinIntegrand, hd]

def expandedSmallFrequency {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (z : (Fin k → ℝ) × ℝ) : Fin k → ℝ :=
  fun i ↦ Sum.elim (fun j : Fin 2 ↦ if j = 0 then 0 else z.2) (fun r ↦ z.1 (e (.inr r))) (e.symm i)

@[simp] theorem expandedSmallFrequency_first {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (z : (Fin k → ℝ) × ℝ) : expandedSmallFrequency e z (e (.inl 0)) = 0 := by simp [expandedSmallFrequency]

@[simp] theorem expandedSmallFrequency_second {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (z : (Fin k → ℝ) × ℝ) : expandedSmallFrequency e z (e (.inl 1)) = z.2 := by simp [expandedSmallFrequency]

@[simp] theorem expandedSmallFrequency_retained {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (z : (Fin k → ℝ) × ℝ) (r : Fin n) : expandedSmallFrequency e z (e (.inr r)) = z.1 (e (.inr r)) := by simp [expandedSmallFrequency]

theorem divisorMellinFactor_extendSmall {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (x : (Fin n → ℕ) × ℕ) (z : (Fin k → ℝ) × ℝ) :
    KernelData.Coefficients.divisorMellinFactor N (extendSmallDivisor e x) (expandedSmallFrequency e z) =
      KernelData.Coefficients.divisorMellinFactor N x.1 (fun r ↦ z.1 (e (.inr r))) * oneDivisorFactor N x.2 z.2 := by
  unfold KernelData.Coefficients.divisorMellinFactor
  rw [← e.prod_comp, Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [extendSmallDivisor_first, extendSmallDivisor_second, extendSmallDivisor_retained,
    expandedSmallFrequency_first, expandedSmallFrequency_second, expandedSmallFrequency_retained,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, Real.log_one, zero_div]
  have hz : KernelData.Coefficients.mellinExponential 0 0 = 1 := by simp [KernelData.Coefficients.mellinExponential]
  rw [hz]
  unfold oneDivisorFactor
  simp only [← Scalar.mellinExponential_eq]
  ring

def augmentedKernelDensity (k : ℕ) (h δ a : ℝ) (z : (Fin k → ℝ) × ℝ) : ℂ :=
  KernelData.Coefficients.kernelMellinDensity k h δ z.1 * KernelData.Coefficients.smallPrimeMellinDensity a z.2

def augmentedKernelDensityPair (k : ℕ) (h δ a : ℝ)
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) : ℂ :=
  augmentedKernelDensity k h δ a z.1 * augmentedKernelDensity k h δ a z.2

theorem augmentedKernelDensityPair_integrable (k : ℕ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (δ : ℝ) :
    Integrable (augmentedKernelDensityPair k h δ a) := by
  have hs : Integrable (augmentedKernelDensity k h δ a) :=
    (KernelData.Coefficients.kernelMellinDensity_integrable k hh δ).mul_prod (KernelData.Coefficients.smallPrimeMellinDensity_integrable ha)
  exact hs.mul_prod hs

theorem primePairDensity_nonzero_coordinate_coprime {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (d f : Fin k → ℕ) (hd : primePairDensity A U d f ≠ 0) (j : Fin k) :
    (d j).Coprime (preSieveModulus U A.modulus) ∧ (f j).Coprime (preSieveModulus U A.modulus) := by
  unfold primePairDensity at hd
  split_ifs at hd with hc
  · have hj0 : (0 : Fin (k + 1)) ≠ j.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_succ] at hv
      omega
    have hwq := hc.1 hj0
    exact ⟨(hwq.of_dvd_right (Nat.dvd_lcm_left _ _)).symm,
      (hwq.of_dvd_right (Nat.dvd_lcm_right _ _)).symm⟩
  · exact (hd rfl).elim

theorem jointCoefficientMellinIntegrand_factor {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (d : Fin k → ℕ) (z : (Fin k → ℝ) × ℝ)
    (hd0 : d (e (.inl 0)) = 1) (hdW : (d (e (.inl 1))).Coprime W)
    (hdS : coordinatePrimeSupport y (d (e (.inl 1)))) :
    jointCoefficientMellinIntegrand e W y h δ a N d z =
      augmentedKernelDensity k h δ a z * KernelData.Coefficients.divisorMellinFactor N d (expandedSmallFrequency e z) := by
  have hfac := divisorMellinFactor_extendSmall e N (projectSmallDivisor e d) z
  rw [extend_projectSmallDivisor e d hd0] at hfac
  unfold jointCoefficientMellinIntegrand
  rw [ite_eq_left hd0]
  unfold markedSmallMellinIntegrand smallPrimeCoefficientMellinIntegrand smallPrimeDivisorFactor
  rw [ite_eq_left ⟨hdW, hdS⟩]
  unfold KernelData.Coefficients.coefficientMellinIntegrand augmentedKernelDensity
  rw [divisorMellinFactor_extend, hfac]
  dsimp only [projectSmallDivisor]
  ring

theorem jointCoefficientMellinIntegrand_zero_of_support {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (d : Fin k → ℕ) (z : (Fin k → ℝ) × ℝ)
    (hdS : ¬coordinatePrimeSupport y (d (e (.inl 1)))) :
    jointCoefficientMellinIntegrand e W y h δ a N d z = 0 := by
  have hc : ¬((d (e (.inl 1))).Coprime W ∧ ∀ p ∈ (d (e (.inl 1))).primeFactors, p ≤ y) := fun hc ↦ hdS hc.2
  have hsmall : smallPrimeDivisorFactor W y N (d (e (.inl 1))) z.2 = 0 := by
    unfold smallPrimeDivisorFactor
    exact ite_eq_right hc
  by_cases hd0 : d (e (.inl 0)) = 1
  · unfold jointCoefficientMellinIntegrand
    rw [ite_eq_left hd0]
    unfold markedSmallMellinIntegrand smallPrimeCoefficientMellinIntegrand
    change KernelData.Coefficients.coefficientMellinIntegrand k h δ N (extendDivisor e (fun r ↦ d (e (.inr r)))) z.1 *
      (KernelData.Coefficients.smallPrimeMellinDensity a z.2 * smallPrimeDivisorFactor W y N (d (e (.inl 1))) z.2) = 0
    rw [hsmall, mul_zero, mul_zero]
  · unfold jointCoefficientMellinIntegrand
    exact ite_eq_right hd0

def jointMomentIntegrand {k n : ℕ} (A : IntegerTemplate k) (U : ℕ) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (y : ℕ) (h δ a N : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ))
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) : ℂ :=
  (primePairDensity A U x.1 x.2 : ℂ) *
    jointCoefficientMellinIntegrand e (preSieveModulus U A.modulus) y h δ a N x.1 z.1 *
      jointCoefficientMellinIntegrand e (preSieveModulus U A.modulus) y h δ a N x.2 z.2

theorem jointMomentIntegrand_factor {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (y : ℕ) (h δ a N : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ))
    (z : ((Fin k → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ)) :
    jointMomentIntegrand A U e y h δ a N x z = augmentedKernelDensityPair k h δ a z *
      smallCappedDirichletTerm A U (e (.inl 0)) (e (.inl 1)) y N x
        (expandedSmallFrequency e z.1) (expandedSmallFrequency e z.2) := by
  by_cases hdensity : primePairDensity A U x.1 x.2 = 0
  · simp [jointMomentIntegrand, smallCappedDirichletTerm, primeDirichletTerm, hdensity]
  have hcop := primePairDensity_nonzero_coordinate_coprime A U x.1 x.2 hdensity (e (.inl 1))
  by_cases hm : x.1 (e (.inl 0)) = 1 ∧ x.2 (e (.inl 0)) = 1
  · by_cases hs : coordinatePrimeSupport y (x.1 (e (.inl 1))) ∧ coordinatePrimeSupport y (x.2 (e (.inl 1)))
    · unfold jointMomentIntegrand
      rw [jointCoefficientMellinIntegrand_factor e _ y h δ a N x.1 z.1 hm.1 hcop.1 hs.1,
        jointCoefficientMellinIntegrand_factor e _ y h δ a N x.2 z.2 hm.2 hcop.2 hs.2]
      unfold augmentedKernelDensityPair smallCappedDirichletTerm primeDirichletTerm
      rw [ite_eq_left hs, ite_eq_left hm]
      simp only [Scalar.divisorMellinFactor_eq]
      ring
    · rcases not_and_or.mp hs with hdS | hfS
      · rw [jointMomentIntegrand, jointCoefficientMellinIntegrand_zero_of_support e _ y h δ a N x.1 z.1 hdS,
          mul_zero, zero_mul, smallCappedDirichletTerm, ite_eq_right hs, mul_zero]
      · rw [jointMomentIntegrand, jointCoefficientMellinIntegrand_zero_of_support e _ y h δ a N x.2 z.2 hfS,
          mul_zero, smallCappedDirichletTerm, ite_eq_right hs, mul_zero]
  · rcases not_and_or.mp hm with hd0 | hf0
    · simp only [jointMomentIntegrand, jointCoefficientMellinIntegrand, ite_eq_right hd0, mul_zero, zero_mul,
        smallCappedDirichletTerm, primeDirichletTerm, ite_eq_right hm, ite_self]
    · simp only [jointMomentIntegrand, jointCoefficientMellinIntegrand, ite_eq_right hf0, mul_zero,
        smallCappedDirichletTerm, primeDirichletTerm, ite_eq_right hm, ite_self]

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
