module

public import Mathlib.Analysis.SpecialFunctions.Bessel

/-! The native integer-order J-Bessel function as an absolutely convergent factorial series. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

def besselSeries (ν : ℕ) (u : ℂ) : ℂ :=
  ∑' j : ℕ, u ^ j / ((j.factorial : ℂ) * ((ν + j).factorial : ℂ))

lemma regularizedHGFunCoeff_nat (ν j : ℕ) :
    Complex.regularizedHGFunCoeff 0 {(ν : ℂ) + 1} j =
      1 / ((j.factorial : ℂ) * ((ν + j).factorial : ℂ)) := by
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton]
  rw [show (ν : ℂ) + 1 + j = ((ν + j : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial]

lemma regularizedHGFun_nat_eq_besselSeries (ν : ℕ) (u : ℂ) :
    Complex.regularizedHGFun 0 {(ν : ℂ) + 1} u = besselSeries ν u := by
  change (∑' j : ℕ, Complex.regularizedHGFunSeries 0 {(ν : ℂ) + 1} j (fun _ => u)) = _
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, regularizedHGFunCoeff_nat, besselSeries]
  apply tsum_congr
  intro j
  ring

lemma summable_besselSeries (ν : ℕ) (u : ℂ) :
    Summable (fun j : ℕ => u ^ j / ((j.factorial : ℂ) * ((ν + j).factorial : ℂ))) := by
  have hh : Summable (fun j : ℕ =>
      Complex.regularizedHGFunSeries 0 {(ν : ℂ) + 1} j (fun _ => u)) :=
    (Complex.regularizedHGFunSeries 0 {(ν : ℂ) + 1}).summable
      (by simp [Complex.radius_regularizedHGFunSeries_zero_eq_top])
  apply hh.congr
  intro j
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, regularizedHGFunCoeff_nat]
  ring

/-- No branch choice occurs at integer order: this is mathlib's native J-Bessel function. -/
theorem besselJ_nat_eq_series (ν : ℕ) (z : ℂ) :
    Complex.besselJ ν (2 * z) = z ^ ν * besselSeries ν (-z ^ 2) := by
  rw [Complex.besselJ, Complex.cpow_natCast, regularizedHGFun_nat_eq_besselSeries]
  congr 2 <;> ring

end

end Erdos287.HolomorphicPoincare
