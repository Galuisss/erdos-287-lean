import Erdos287.BesselConnection.ArgumentDerivatives

/-! Exact order reflection and conjugation identities for genuine K and its derivative. -/

namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

open BesselTransform

@[simp] theorem K_neg_order (ν : ℂ) (x : ℝ) : K (-ν) x = K ν x := by
  unfold K
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kIntegrand, neg_mul, Complex.cosh_neg]

@[simp] theorem firstDerivative_neg_order (ν : ℂ) (x : ℝ) :
    firstDerivative (-ν) x = firstDerivative ν x := by
  unfold firstDerivative
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [firstIntegrand, kIntegrand, neg_mul, Complex.cosh_neg]

@[simp] theorem K_conj (ν : ℂ) (x : ℝ) : K (conj ν) x = conj (K ν x) := by
  rw [K, K, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kIntegrand, map_mul, Complex.conj_ofReal, ← Complex.cosh_conj]

@[simp] theorem firstDerivative_conj (ν : ℂ) (x : ℝ) :
    firstDerivative (conj ν) x = conj (firstDerivative ν x) := by
  rw [firstDerivative, firstDerivative, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [firstIntegrand, kIntegrand, map_mul, map_neg, Complex.conj_ofReal,
    ← Complex.cosh_conj]

end
end Erdos287.BesselConnection
