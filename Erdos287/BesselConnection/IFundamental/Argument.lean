import Erdos287.BesselConnection.IFundamental.Normalized
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! First and second argument derivatives of the actual native I function near the origin. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselSeries

def IPrefactor (ν z : ℂ) : ℂ := (z / 2) ^ ν / Complex.Gamma (ν + 1)
def IFirst (ν z : ℂ) : ℂ := IPrefactor ν z *
  (ν / z * normalizedSeries ν ((z / 2) ^ 2) + z / 2 * normalizedFirst ν ((z / 2) ^ 2))
def ISecond (ν z : ℂ) : ℂ := IPrefactor ν z *
  (ν * (ν - 1) / z ^ 2 * normalizedSeries ν ((z / 2) ^ 2) +
    (ν + 1 / 2) * normalizedFirst ν ((z / 2) ^ 2) + z ^ 2 / 4 * normalizedSecond ν ((z / 2) ^ 2))

lemma I_eq_normalized {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) (z : ℂ) :
    I ν z = IPrefactor ν z * normalizedSeries ν ((z / 2) ^ 2) := by
  rw [normalizedSeries_eq_tsum, tsum_term_eq_one_add_remainder hν]
  exact I_eq_prefactor_mul_remainder hν

lemma hasDerivAt_IPrefactor (ν : ℂ) {z : ℂ} (hz : z / 2 ∈ Complex.slitPlane) :
    HasDerivAt (IPrefactor ν) (IPrefactor ν z * ν / z) z := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simpa using hz
  have hb : z / 2 ≠ 0 := div_ne_zero hz0 (by norm_num)
  have hd := (((hasDerivAt_id z).div_const (2 : ℂ)).cpow_const (c := ν) hz).div_const (Complex.Gamma (ν + 1))
  convert! hd using 1
  dsimp only [IPrefactor, id_eq]
  rw [Complex.cpow_sub ν 1 hb, Complex.cpow_one]
  field_simp

lemma hasDerivAt_IArgument (z : ℂ) :
    HasDerivAt (fun z : ℂ => (z / 2) ^ 2) (z / 2) z := by
  convert! ((hasDerivAt_id z).div_const (2 : ℂ)).pow 2 using 1
  simp only [id_eq]
  ring

theorem hasDerivAt_I_complex {ν z : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re)
    (hz : z / 2 ∈ Complex.slitPlane) (hw : ‖(z / 2) ^ 2‖ < 1 / 8) :
    HasDerivAt (I ν) (IFirst ν z) z := by
  have hG := (hasDerivAt_normalizedSeries hν hw).comp z (hasDerivAt_IArgument z)
  have hd := (hasDerivAt_IPrefactor ν hz).mul hG
  convert! hd using 1
  · exact funext (fun z => I_eq_normalized hν z)
  · dsimp [IFirst]
    ring

theorem hasDerivAt_IFirst_complex {ν z : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re)
    (hz : z / 2 ∈ Complex.slitPlane) (hw : ‖(z / 2) ^ 2‖ < 1 / 16) :
    HasDerivAt (IFirst ν) (ISecond ν z) z := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simpa using hz
  have hG := (hasDerivAt_normalizedSeries hν (hw.trans (by norm_num))).comp z (hasDerivAt_IArgument z)
  have hG1 := (hasDerivAt_normalizedFirst hν hw).comp z (hasDerivAt_IArgument z)
  have hQ := (hasDerivAt_const z ν).div (hasDerivAt_id z) hz0
  have hZ := (hasDerivAt_id z).div_const (2 : ℂ)
  have hd := (hasDerivAt_IPrefactor ν hz).mul ((hQ.mul hG).add (hZ.mul hG1))
  convert! hd using 1
  dsimp [ISecond]
  field_simp
  ring

theorem I_bessel_equation {ν z : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re)
    (hz : z ≠ 0) (hw : ‖(z / 2) ^ 2‖ < 1 / 16) :
    z ^ 2 * ISecond ν z + z * IFirst ν z - (z ^ 2 + ν ^ 2) * I ν z = 0 := by
  have hG := normalized_bessel_equation hν hw
  have heq : z ^ 2 * ISecond ν z + z * IFirst ν z - (z ^ 2 + ν ^ 2) * I ν z =
      IPrefactor ν z * z ^ 2 * ((z / 2) ^ 2 * normalizedSecond ν ((z / 2) ^ 2) +
        (ν + 1) * normalizedFirst ν ((z / 2) ^ 2) - normalizedSeries ν ((z / 2) ^ 2)) := by
    rw [I_eq_normalized hν]
    dsimp only [ISecond, IFirst]
    field_simp
    ring
  rw [heq, hG, mul_zero]

lemma small_argument_norm {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    ‖((x : ℂ) / 2) ^ 2‖ < 1 / 16 := by
  rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  nlinarith

theorem hasDerivAt_I {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    HasDerivAt (fun x : ℝ => I ν x) (IFirst ν x) x := by
  have hs : (x : ℂ) / 2 ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      (Complex.ofReal_mem_slitPlane.mpr (by positivity : (0 : ℝ) < x / 2))
  exact (hasDerivAt_I_complex hν hs ((small_argument_norm hx hx').trans (by norm_num))).comp_ofReal

theorem hasDerivAt_IFirst {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    HasDerivAt (fun x : ℝ => IFirst ν x) (ISecond ν x) x := by
  have hs : (x : ℂ) / 2 ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      (Complex.ofReal_mem_slitPlane.mpr (by positivity : (0 : ℝ) < x / 2))
  exact (hasDerivAt_IFirst_complex hν hs (small_argument_norm hx hx')).comp_ofReal

end

end Erdos287.BesselConnection
