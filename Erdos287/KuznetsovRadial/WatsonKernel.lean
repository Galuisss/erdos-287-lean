import Erdos287.KuznetsovRadial.WatsonBounds

/-! The genuine oscillatory Watson kernel and its logarithmic parameter derivatives. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def watsonA (b t : ℝ) : ℝ := b * Real.exp t
def watsonC (b t : ℝ) : ℝ := 2 * b * Real.exp (t / 2)
def watsonArgument (b t u : ℝ) : ℝ := watsonC b t * Real.cosh u
def watsonPhase (b t u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((watsonA b t - b) * Real.sinh u : ℝ) : ℂ))

def watsonKernel (ν : ℂ) (b t u : ℝ) : ℂ :=
  watsonPhase b t u * BesselTransform.K (2 * ν) (watsonArgument b t u)

def watsonFirstKernel (ν : ℂ) (b t u : ℝ) : ℂ :=
  watsonPhase b t u *
    (((watsonArgument b t u : ℝ) : ℂ) / 2 *
        BesselConnection.firstDerivative (2 * ν) (watsonArgument b t u) +
      Complex.I * (watsonA b t : ℂ) * (Real.sinh u : ℂ) *
        BesselTransform.K (2 * ν) (watsonArgument b t u))

def watsonSecondKernel (ν : ℂ) (b t u : ℝ) : ℂ :=
  watsonPhase b t u *
    (((watsonArgument b t u : ℝ) : ℂ) ^ 2 / 4 *
        BesselConnection.secondDerivative (2 * ν) (watsonArgument b t u) +
      (((watsonArgument b t u : ℝ) : ℂ) / 4 + Complex.I * (watsonA b t : ℂ) *
        (watsonArgument b t u : ℂ) * (Real.sinh u : ℂ)) *
        BesselConnection.firstDerivative (2 * ν) (watsonArgument b t u) +
      (Complex.I * (watsonA b t : ℂ) * (Real.sinh u : ℂ) -
        (watsonA b t : ℂ) ^ 2 * (Real.sinh u : ℂ) ^ 2) *
        BesselTransform.K (2 * ν) (watsonArgument b t u))

lemma hasDerivAt_watsonA (b t : ℝ) : HasDerivAt (watsonA b) (watsonA b t) t :=
  (Real.hasDerivAt_exp t).const_mul b

lemma hasDerivAt_watsonC (b t : ℝ) :
    HasDerivAt (watsonC b) (watsonC b t / 2) t := by
  convert! ((Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).const_mul
    (2 * b) using 1 <;> dsimp [watsonC] <;> ring

lemma hasDerivAt_watsonArgument (b t u : ℝ) :
    HasDerivAt (fun t => watsonArgument b t u) (watsonArgument b t u / 2) t := by
  convert! (hasDerivAt_watsonC b t).mul_const (Real.cosh u) using 1 <;>
    dsimp [watsonArgument] <;> ring

lemma hasDerivAt_watsonPhase (b t u : ℝ) :
    HasDerivAt (fun t => watsonPhase b t u)
      (watsonPhase b t u * (Complex.I * (watsonA b t : ℂ) * (Real.sinh u : ℂ))) t := by
  convert! (((((hasDerivAt_watsonA b t).sub_const b).mul_const
    (Real.sinh u)).ofReal_comp).const_mul Complex.I).cexp using 1 <;>
    simp only [watsonPhase, Complex.ofReal_mul] <;> ring

lemma norm_watsonPhase (b t u : ℝ) : ‖watsonPhase b t u‖ = 1 := by
  simp [watsonPhase, Complex.norm_exp]

theorem hasDerivAt_watsonKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    HasDerivAt (fun t => watsonKernel ν b t u) (watsonFirstKernel ν b t u) t := by
  have hx : 0 < watsonArgument b t u := by
    unfold watsonArgument watsonC; positivity
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) hx).scomp t
    (hasDerivAt_watsonArgument b t u)
  convert! (hasDerivAt_watsonPhase b t u).mul hK using 1
  simp only [watsonFirstKernel, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.real_smul, Function.comp_apply]
  ring

theorem hasDerivAt_watsonFirstKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    HasDerivAt (fun t => watsonFirstKernel ν b t u) (watsonSecondKernel ν b t u) t := by
  have hx : 0 < watsonArgument b t u := by
    unfold watsonArgument watsonC; positivity
  have hK := (BesselConnection.hasDerivAt_K (2 * ν) hx).scomp t
    (hasDerivAt_watsonArgument b t u)
  have hD := (BesselConnection.hasDerivAt_firstDerivative (2 * ν) hx).scomp t
    (hasDerivAt_watsonArgument b t u)
  have hw := ((hasDerivAt_watsonArgument b t u).ofReal_comp).div_const 2
  have ha := (((hasDerivAt_watsonA b t).ofReal_comp.const_mul Complex.I).mul_const
    (Real.sinh u : ℂ))
  convert! (hasDerivAt_watsonPhase b t u).mul ((hw.mul hD).add (ha.mul hK)) using 1
  simp only [watsonSecondKernel, watsonFirstKernel, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.real_smul, Function.comp_apply, Pi.add_apply, Pi.mul_apply]
  ring_nf
  simp only [Complex.I_sq, mul_neg_one]
  ring

@[fun_prop] lemma continuous_K_cosh (ν : ℂ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun u : ℝ => BesselTransform.K ν (d * Real.cosh u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact ContinuousAt.comp (f := fun v : ℝ => d * Real.cosh v) (x := u)
    (BesselConnection.hasDerivAt_K ν (mul_pos hd (Real.cosh_pos u))).continuousAt (by fun_prop)

@[fun_prop] lemma continuous_KFirst_cosh (ν : ℂ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun u : ℝ => BesselConnection.firstDerivative ν (d * Real.cosh u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact ContinuousAt.comp (f := fun v : ℝ => d * Real.cosh v) (x := u)
    (BesselConnection.hasDerivAt_firstDerivative ν
      (mul_pos hd (Real.cosh_pos u))).continuousAt (by fun_prop)

@[fun_prop] lemma continuous_KSecond_cosh (ν : ℂ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun u : ℝ => BesselConnection.secondDerivative ν (d * Real.cosh u)) := by
  have heq (u : ℝ) : BesselConnection.secondDerivative ν (d * Real.cosh u) =
      ((((d * Real.cosh u : ℝ) : ℂ) ^ 2 + ν ^ 2) *
        BesselTransform.K ν (d * Real.cosh u) - ((d * Real.cosh u : ℝ) : ℂ) *
        BesselConnection.firstDerivative ν (d * Real.cosh u)) /
          ((d * Real.cosh u : ℝ) : ℂ) ^ 2 := by
    have hx := mul_pos hd (Real.cosh_pos u)
    have he := BesselConnection.K_bessel_equation ν hx
    apply (eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'))).mpr
    linear_combination he
  simp_rw [heq]
  apply Continuous.div
  · have hK := continuous_K_cosh ν hd
    have hD := continuous_KFirst_cosh ν hd
    fun_prop
  · fun_prop
  · intro u
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_pos hd (Real.cosh_pos u)).ne')

theorem continuous_watsonKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Continuous (watsonKernel ν b t) := by
  have hK := continuous_K_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  unfold watsonKernel watsonPhase watsonArgument
  fun_prop

theorem continuous_watsonFirstKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Continuous (watsonFirstKernel ν b t) := by
  unfold watsonFirstKernel watsonArgument
  have hK := continuous_K_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  have hD := continuous_KFirst_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  unfold watsonPhase
  fun_prop

theorem continuous_watsonSecondKernel (ν : ℂ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Continuous (watsonSecondKernel ν b t) := by
  unfold watsonSecondKernel watsonArgument
  have hK := continuous_K_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  have hD := continuous_KFirst_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  have hDD := continuous_KSecond_cosh (2 * ν) (show 0 < watsonC b t by unfold watsonC; positivity)
  unfold watsonPhase
  fun_prop

end

end Erdos287.KuznetsovRadial
