import Erdos287.BesselConnection.Wronskian
import Erdos287.BesselSeries.Native

/-! The exact algebra which turns three genuine Wronskians into the K/I connection formula. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselTransform BesselSeries

/-- The three-by-three determinant identity for the normalized Wronskians. -/
lemma wronskian_elimination (f fp g gp h hp : ℝ → ℂ) (x : ℝ) :
    wronskian g gp h hp x * f x =
      wronskian f fp h hp x * g x - wronskian f fp g gp x * h x := by
  unfold wronskian
  ring

/-- Once their actual Wronskians are evaluated, the standard K/I formula is pure algebra. -/
theorem K_eq_connection_of_wronskians {ν : ℂ} {x : ℝ} {ip im : ℝ → ℂ}
    (hSin : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    (hp : wronskian (K ν) (firstDerivative ν) (fun x => I ν x) ip x = 1)
    (hm : wronskian (K ν) (firstDerivative ν) (fun x => I (-ν) x) im x = 1)
    (hdet : wronskian (fun x => I (-ν) x) im (fun x => I ν x) ip x =
      2 * Complex.sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ)) :
    K ν x = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) * (I (-ν) x - I ν x) := by
  have h := wronskian_elimination (K ν) (firstDerivative ν)
    (fun x => I (-ν) x) im (fun x => I ν x) ip x
  rw [hp, hm, hdet, one_mul, one_mul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  field_simp at h
  linear_combination h

/-- The determinant's Frobenius coefficient is the exact Euler reflection factor. -/
lemma gamma_wronskian_coefficient (ν : ℂ) :
    2 * ν / (Complex.Gamma (1 - ν) * Complex.Gamma (ν + 1)) =
      2 * Complex.sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ) := by
  by_cases hν : ν = 0
  · simp [hν]
  rw [Complex.Gamma_add_one ν hν]
  calc
    _ = (ν * 2) / (ν * (Complex.Gamma ν * Complex.Gamma (1 - ν))) := by
      congr 1 <;> ring
    _ = 2 / (Complex.Gamma ν * Complex.Gamma (1 - ν)) := mul_div_mul_left _ _ hν
    _ = _ := by rw [Complex.Gamma_mul_Gamma_one_sub, div_div_eq_mul_div]

lemma sin_pi_imag_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * Complex.I)) ≠ 0 := by
  rw [← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
  apply mul_ne_zero _ Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr (mt Real.sinh_eq_zero.mp (mul_ne_zero Real.pi_ne_zero ht))

end
end Erdos287.BesselConnection
