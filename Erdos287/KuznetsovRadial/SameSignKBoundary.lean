import Erdos287.KuznetsovRadial.SameSignTestResidues
import Erdos287.BesselConnection.Connection

/-! Exact rotated native-K boundary values and the genuine DI same-sign J kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform BesselSeries
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma cpow_mul_positive_real (z ν : ℂ) (hz : z ≠ 0) {x : ℝ} (hx : 0 < x) :
    (z * (x : ℂ)) ^ ν = z ^ ν * (x : ℂ) ^ ν := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz hxC), Complex.log_mul_ofReal x hx z hz,
    Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx.le,
    add_mul, Complex.exp_add]
  ring

lemma nativeI_rotate_pos (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    I ν (Complex.I * (x : ℂ)) =
      Complex.exp (((Real.pi : ℂ) / 2) * Complex.I * ν) * Complex.besselJ ν x := by
  have hx2 : 0 < x / 2 := by positivity
  have he : Complex.I * (x : ℂ) / 2 = Complex.I * ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  have he' : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold I Complex.besselJ
  rw [he, he', cpow_mul_positive_real Complex.I ν Complex.I_ne_zero hx2,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I, mul_pow, Complex.I_sq,
    neg_one_mul]
  ring

lemma nativeI_rotate_neg (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    I ν (-Complex.I * (x : ℂ)) =
      Complex.exp (-(((Real.pi : ℂ) / 2) * Complex.I * ν)) * Complex.besselJ ν x := by
  have hx2 : 0 < x / 2 := by positivity
  have he : -Complex.I * (x : ℂ) / 2 = -Complex.I * ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  have he' : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
  unfold I Complex.besselJ
  rw [he, he', cpow_mul_positive_real (-Complex.I) ν (neg_ne_zero.mpr Complex.I_ne_zero) hx2,
    Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I,
    mul_pow, neg_sq, Complex.I_sq, neg_one_mul]
  rw [show (-((Real.pi : ℂ) / 2)) * Complex.I * ν =
    -(((Real.pi : ℂ) / 2) * Complex.I * ν) by ring]
  ring

def nativeKContinuation (ν z : ℂ) : ℂ :=
  (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) * (I (-ν) z - I ν z)

/-- On its genuine positive argument interval this is the actual K integral already constructed. -/
theorem nativeKContinuation_eq_K {ν : ℂ} (hν : ν ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    nativeKContinuation ν x = K ν x :=
  (BesselConnection.K_eq_I_connection hν hs hx hx').symm

lemma exp_pair_eq_two_cos (z : ℂ) :
    Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I)) = 2 * Complex.cos z := by
  rw [← Complex.cosh_mul_I]
  simp only [Complex.cosh]
  ring

/-- The exact sum of the two native K boundary values, at every nonsingular order. -/
theorem nativeKContinuation_rotated_sum {ν : ℂ}
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ} (hx : 0 < x) :
    nativeKContinuation ν (Complex.I * (x : ℂ)) +
      nativeKContinuation ν (-Complex.I * (x : ℂ)) =
        (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
          (Complex.besselJ (-ν) x - Complex.besselJ ν x) := by
  have hdouble : Complex.sin ((Real.pi : ℂ) * ν) =
      2 * Complex.sin ((Real.pi : ℂ) * ν / 2) * Complex.cos ((Real.pi : ℂ) * ν / 2) := by
    calc
      _ = Complex.sin (2 * ((Real.pi : ℂ) * ν / 2)) := by congr 1; ring
      _ = _ := Complex.sin_two_mul _
  have hs' : Complex.sin ((Real.pi : ℂ) * ν / 2) ≠ 0 := by
    intro hh
    exact hs (by rw [hdouble, hh]; ring)
  have hc : Complex.cos ((Real.pi : ℂ) * ν / 2) ≠ 0 := by
    intro hh
    exact hs (by rw [hdouble, hh]; ring)
  unfold nativeKContinuation
  rw [nativeI_rotate_pos (-ν) hx, nativeI_rotate_pos ν hx,
    nativeI_rotate_neg (-ν) hx, nativeI_rotate_neg ν hx]
  have ha : (Real.pi : ℂ) / 2 * Complex.I * ν = ((Real.pi : ℂ) * ν / 2) * Complex.I := by ring
  have ha' : (Real.pi : ℂ) / 2 * Complex.I * (-ν) = -(((Real.pi : ℂ) * ν / 2) * Complex.I) := by ring
  rw [ha, ha', neg_neg]
  calc
    _ = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) *
        (Complex.exp (((Real.pi : ℂ) * ν / 2) * Complex.I) +
          Complex.exp (-(((Real.pi : ℂ) * ν / 2) * Complex.I))) *
            (Complex.besselJ (-ν) x - Complex.besselJ ν x) := by ring
    _ = _ := by
      rw [exp_pair_eq_two_cos, hdouble]
      field_simp
      <;> ring

/-- The genuine DI same-sign kernel is the negative sum of the two rotated K boundary values. -/
theorem nativeKContinuation_rotated_sum_sameSign {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) {x : ℝ} (hx : 0 < x) :
    nativeKContinuation (2 * Complex.I * t) (Complex.I * (x : ℂ)) +
      nativeKContinuation (2 * Complex.I * t) (-Complex.I * (x : ℂ)) = -sameSignKernel t x := by
  rw [nativeKContinuation_rotated_sum hs hx, sameSignKernel, ite_eq_right ht]
  rw [show (Real.pi : ℂ) * (2 * Complex.I * t) / 2 = ((Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.sin_mul_I]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem nativeKContinuation_rotated_sum_real {t : ℝ} (ht : t ≠ 0) {x : ℝ} (hx : 0 < x) :
    nativeKContinuation (2 * Complex.I * (t : ℂ)) (Complex.I * (x : ℂ)) +
      nativeKContinuation (2 * Complex.I * (t : ℂ)) (-Complex.I * (x : ℂ)) =
        -sameSignKernel (t : ℂ) x := by
  apply nativeKContinuation_rotated_sum_sameSign (Complex.ofReal_ne_zero.mpr ht) _ hx
  have he : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he]
  exact BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)

def nativeKRotatedTestTransform {Y : ℝ} (g : LogTest Y) (ν : ℂ) : ℂ :=
  ∫ u : ℝ, (nativeKContinuation ν (Complex.I * (Real.exp u : ℂ)) +
    nativeKContinuation ν (-Complex.I * (Real.exp u : ℂ))) * g.profile u

lemma integrable_nativeKRotatedTestTransform {Y : ℝ} (g : LogTest Y) {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Integrable (fun u : ℝ => (nativeKContinuation (2 * Complex.I * t) (Complex.I * (Real.exp u : ℂ)) +
      nativeKContinuation (2 * Complex.I * t) (-Complex.I * (Real.exp u : ℂ))) * g.profile u) := by
  apply (integrable_sameSignKernel_nonzero g ht).neg.congr
  exact Eventually.of_forall (fun u => by
    dsimp only [Pi.neg_apply]
    rw [nativeKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos u)]
    ring)

/-- The exact actual DI test average is the sum of the two native K boundary averages. -/
theorem nativeKRotatedTestTransform_eq_sameSignTransform {Y : ℝ} (g : LogTest Y) {t : ℂ}
    (ht : t ≠ 0) (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    nativeKRotatedTestTransform g (2 * Complex.I * t) = -sameSignTransform g.physical t := by
  rw [nativeKRotatedTestTransform, sameSignTransform_eq_logIntegral, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only
    rw [nativeKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos u)]
    ring)

end

end Erdos287.KuznetsovRadial
