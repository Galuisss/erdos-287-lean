import Erdos287.KuznetsovRadial.WatsonIdentity
import Erdos287.KuznetsovRadial.DIProfileCoordinates
import Erdos287.KuznetsovRadial.KShiftIntegrability

/-! The actual Fourier kernel for inversion of Watson's native product formula. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def inverseWatsonRoot (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2)

def inverseWatsonKernel (ν : ℂ) (p s : ℝ) : ℂ :=
  BesselTransform.K (2 * ν) (p * inverseWatsonRoot s) / (inverseWatsonRoot s : ℂ)

def inverseWatsonFirst (ν : ℂ) (p s : ℝ) : ℂ :=
  ((p : ℂ) * (s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2) *
      BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s) -
    ((s : ℂ) / (inverseWatsonRoot s : ℂ) ^ 3) *
      BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)

def inverseWatsonSecond (ν : ℂ) (p s : ℝ) : ℂ :=
  ((p : ℂ) ^ 2 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 3) *
      BesselConnection.secondDerivative (2 * ν) (p * inverseWatsonRoot s) +
    ((p : ℂ) / (inverseWatsonRoot s : ℂ) ^ 2 -
      3 * (p : ℂ) * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 4) *
        BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s) +
    (3 * (s : ℂ) ^ 2 / (inverseWatsonRoot s : ℂ) ^ 5 -
      1 / (inverseWatsonRoot s : ℂ) ^ 3) *
        BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)

lemma inverseWatsonRoot_pos (s : ℝ) : 0 < inverseWatsonRoot s := by
  unfold inverseWatsonRoot
  positivity

lemma inverseWatsonRoot_sq (s : ℝ) : inverseWatsonRoot s ^ 2 = 1 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma inverseWatsonRoot_ge_one (s : ℝ) : 1 ≤ inverseWatsonRoot s := by
  nlinarith [inverseWatsonRoot_pos s, inverseWatsonRoot_sq s, sq_nonneg s]

lemma inverseWatsonRoot_ge_abs (s : ℝ) : |s| ≤ inverseWatsonRoot s := by
  nlinarith [inverseWatsonRoot_pos s, inverseWatsonRoot_sq s, sq_abs s, abs_nonneg s]

lemma hasDerivAt_inverseWatsonRoot (s : ℝ) :
    HasDerivAt inverseWatsonRoot (s / inverseWatsonRoot s) s := by
  have hsq : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
    convert! ((hasDerivAt_id s).pow 2).const_add 1 using 1 <;> simp
  convert! (Real.hasDerivAt_sqrt (show 1 + s ^ 2 ≠ 0 by positivity)).comp s hsq using 1
  unfold inverseWatsonRoot
  ring

theorem hasDerivAt_inverseWatsonKernel (ν : ℂ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    HasDerivAt (inverseWatsonKernel ν p) (inverseWatsonFirst ν p s) s := by
  have hz := hasDerivAt_inverseWatsonRoot s
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) (mul_pos hp (inverseWatsonRoot_pos s))).scomp s
    (hz.const_mul p)
  have hzc : (inverseWatsonRoot s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inverseWatsonRoot_pos s).ne'
  convert! hK.div hz.ofReal_comp hzc using 1
  simp only [inverseWatsonFirst, Function.comp_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_div]
  field_simp

theorem hasDerivAt_inverseWatsonFirst (ν : ℂ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    HasDerivAt (inverseWatsonFirst ν p) (inverseWatsonSecond ν p s) s := by
  have hz := (hasDerivAt_inverseWatsonRoot s).ofReal_comp
  have hs := (Complex.ofRealCLM.hasDerivAt (x := s))
  have harg := (hasDerivAt_inverseWatsonRoot s).const_mul p
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) (mul_pos hp (inverseWatsonRoot_pos s))).scomp s harg
  have hD := (BesselConnection.hasDerivAt_firstDerivative (2 * ν) (mul_pos hp (inverseWatsonRoot_pos s))).scomp s harg
  have hzc : (inverseWatsonRoot s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inverseWatsonRoot_pos s).ne'
  have hcoef1 := (hs.const_mul (p : ℂ)).div (hz.pow 2) (pow_ne_zero _ hzc)
  have hcoef0 := hs.div (hz.pow 3) (pow_ne_zero _ hzc)
  convert! (hcoef1.mul hD).sub (hcoef0.mul hK) using 1
  simp only [inverseWatsonSecond, Complex.ofRealCLM_apply, Function.comp_apply,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Pi.pow_apply, Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

theorem inverseWatson_native_uniform_bounds (ν : ℂ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    ‖BesselTransform.K (2 * ν) (p * inverseWatsonRoot s)‖ ≤
        watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) ∧
    ‖BesselConnection.firstDerivative (2 * ν) (p * inverseWatsonRoot s)‖ ≤
        watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) ∧
    ‖BesselConnection.secondDerivative (2 * ν) (p * inverseWatsonRoot s)‖ ≤
        watsonBoundConstant (2 * ν) p * Real.exp (-(p / 2) * |s|) := by
  have h := nativeK_cosh_uniform_bounds (2 * ν) hp le_rfl (Real.arsinh s)
  rw [Real.cosh_arsinh] at h
  have he : Real.exp (-(p / 2) * inverseWatsonRoot s) ≤ Real.exp (-(p / 2) * |s|) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (inverseWatsonRoot_ge_abs s) hp.le]
  have hB : 0 ≤ watsonBoundConstant (2 * ν) p := (watsonBoundConstant_pos _ hp).le
  have hh := mul_le_mul_of_nonneg_left he hB
  exact ⟨h.1.trans hh, h.2.1.trans hh, h.2.2.trans hh⟩

end

end Erdos287.KuznetsovRadial
