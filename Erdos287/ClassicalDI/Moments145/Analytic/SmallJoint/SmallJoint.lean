import Erdos287.ClassicalDI.SieveModel.Core
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.SmallCoordinate

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open KernelData.Coefficients ZeroMomentMellin MaynardSieve

def jointSmallCoefficients {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) : (Fin k → ℕ) →₀ ℝ :=
  Finsupp.mapDomain (extendSmallDivisor e) (markedSmallCoefficients e W y h δ a N hh ha hN)

@[simp] theorem jointSmallCoefficients_apply_extend {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) (x : (Fin n → ℕ) × ℕ) :
    jointSmallCoefficients e W y h δ a N hh ha hN (extendSmallDivisor e x) =
      markedCoefficients e (KernelData.Coefficients.coefficients k h δ N hh hN) x.1 * KernelData.Coefficients.smallPrimeCoefficient W y a N x.2 := by
  rw [jointSmallCoefficients, Finsupp.mapDomain_apply_of_injective (extendSmallDivisor_injective e), markedSmallCoefficients_apply]

theorem jointSmallCoefficients_support {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (W y : ℕ)
    (h δ a N : ℝ) (hh : 0 < h) (ha : 0 < a) (hN : 1 < N) :
    (jointSmallCoefficients e W y h δ a N hh ha hN).support =
      (markedSmallCoefficients e W y h δ a N hh ha hN).support.image (extendSmallDivisor e) :=
  Finsupp.mapDomain_support_of_injective (extendSmallDivisor_injective e) _


attribute [local irreducible] sieveDimension

theorem sieve_jointSmallCoefficients_support {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (W y : ℕ) {N : ℝ} (hN : 1 < N) {d : Fin sieveDimension → ℕ}
    (hd : d ∈ (jointSmallCoefficients e W y KernelData.kernelH δ (δ ^ 2) N KernelData.kernelH_pos
      (by norm_num [δ]) hN).support) :
    (∀ j, 0 < d j) ∧ ((∏ j, d j : ℕ) : ℝ) ≤ N ^ (δ + 2 * δ ^ 2) ∧
      d (e (.inl 0)) = 1 ∧ (d (e (.inl 1))).Coprime W ∧
        ∀ p ∈ (d (e (.inl 1))).primeFactors, p ≤ y := by
  rw [jointSmallCoefficients_support] at hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  have hprod := Finsupp.mem_support_iff.mp hx
  rw [markedSmallCoefficients_apply] at hprod
  have hord := (mul_ne_zero_iff.mp hprod).1
  have hrho := (mul_ne_zero_iff.mp hprod).2
  have hl : x.1 ∈ (SieveModel.markedCoefficients e N hN).support := Finsupp.mem_support_iff.mpr hord
  obtain ⟨hpos, hNprod⟩ := SieveModel.markedCoefficients_support e hN hl
  obtain ⟨hrpos, hrN, hrW, hry⟩ := KernelData.Coefficients.smallPrimeCoefficient_ne_zero_support W y (by norm_num [δ]) hN hrho
  refine ⟨?_, ?_, extendSmallDivisor_first e x, ?_, ?_⟩
  · intro j
    obtain ⟨u, rfl⟩ := e.surjective j
    rcases u with b | r
    · fin_cases b
      · simp [extendSmallDivisor]
      · simpa [extendSmallDivisor] using hrpos
    · simpa only [extendSmallDivisor_retained] using hpos r
  · rw [extendSmallDivisor_prod, Nat.cast_mul]
    calc
      _ ≤ N ^ (2 * δ ^ 2) * N ^ δ := mul_le_mul hrN hNprod (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by linarith : 0 < N)]; congr 1; ring
  · simpa only [extendSmallDivisor_second] using hrW
  · simpa only [extendSmallDivisor_second] using hry

theorem abs_sieve_jointSmallCoefficients_le_one {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (W y : ℕ) (N : ℝ) (hN : 1 < N) (d : Fin sieveDimension → ℕ) :
    |jointSmallCoefficients e W y KernelData.kernelH δ (δ ^ 2) N KernelData.kernelH_pos
      (by norm_num [δ]) hN d| ≤ 1 := by
  classical
  by_cases hd : d ∈ (jointSmallCoefficients e W y KernelData.kernelH δ (δ ^ 2) N KernelData.kernelH_pos
      (by norm_num [δ]) hN).support
  · rw [jointSmallCoefficients_support] at hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    rw [jointSmallCoefficients, Finsupp.mapDomain_apply_of_injective (extendSmallDivisor_injective e)]
    exact abs_sieve_markedSmallCoefficients_le_one e W y N hN x
  · have hz := Finsupp.notMem_support_iff.mp hd
    rw [hz, abs_zero]
    norm_num

theorem jointSmallCoefficients_eq_actual {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) :
    jointSmallCoefficients e (SieveModel.modulus A) (SinglePrimeMoment.rhoPrimeCutoff N)
      KernelData.kernelH δ (δ ^ 2) N KernelData.kernelH_pos (by norm_num [δ]) hN =
        SieveModel.jointSmallCoefficients A e N hN := by
  rfl


end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
