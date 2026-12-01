import Erdos287.ClassicalDI.Bessel.HalfStrip
import Erdos287.BesselTransform.Kernel
import Erdos287.ClassicalDI.Bessel.SourceLower
import Erdos287.BesselTransform.ExceptionalContinuity
import Erdos287.BesselTransform.ConcreteTest


namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselSeries

lemma norm_remainderDeriv_le {δ : ℝ} (hδ : 0 < δ) {z w : ℂ} (hz : -1 + δ ≤ z.re)
    (hw : 2 * ‖w‖ / δ < 1) :
    ‖remainderDeriv w z‖ ≤ δ⁻¹ * ((2 * ‖w‖ / δ) / (1 - 2 * ‖w‖ / δ)) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * ‖w‖ / δ) hw
  have hmaj := (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left δ⁻¹
  have hs : Summable (fun n : ℕ ↦ ‖termDeriv w z (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_termDeriv_le hδ hz w (n+1)) hmaj
  calc
    _ ≤ ∑' n : ℕ, ‖termDeriv w z (n + 1)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, δ⁻¹ * (2 * ‖w‖ / δ) ^ (n + 1) :=
      hs.tsum_le_tsum (fun n ↦ norm_termDeriv_le hδ hz w (n+1)) hmaj
    _ = _ := by
      rw [tsum_mul_left]
      simp_rw [pow_succ, mul_comm _ (2 * ‖w‖ / δ)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hw]
      ring

end
end Erdos287.ClassicalDI.Bessel

namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselSeries Erdos287.BesselOrder Erdos287.BesselTransform
open MeasureTheory Set Filter
open scoped Topology

lemma ratio_le_two_mul {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) :
    q / (1 - q) ≤ 2 * q := by
  apply (div_le_iff₀ (by linarith : 0 < 1-q)).mpr
  nlinarith

lemma fixed_remainder_bounds {a x z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hz : -1 + a ≤ z) (hx : 0 ≤ x) (hsmall : x^2 ≤ a^2 / 1000) :
    |realR x z| ≤ 1 / 4 ∧ |deriv (realR x) z| ≤ 1 / 4 ∧
      HasDerivAt (realR x) (deriv (realR x) z) z := by
  have hδ : 0 < a/2 := by positivity
  have hzδ : -1 + a/2 < (z : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  have hq : 0 ≤ x^2/a := by positivity
  have hqa : x^2/a ≤ a/1000 := (div_le_iff₀ ha).mpr (by nlinarith)
  have hqhalf : x^2/a ≤ 1/2 := by linarith
  have hw : 2 * ‖-((x : ℂ)/2)^2‖ / (a/2) = x^2/a := by
    rw [norm_neg, norm_square_argument hx]
    field_simp
    <;> ring
  have hd := hasDerivAt_remainder hδ (w := -((x : ℂ)/2)^2)
    (by rw [hw]; linarith) hzδ
  have hdr : HasDerivAt (realR x) (remainderDeriv (-((x : ℂ)/2)^2) z).re z := by
    change HasDerivAt (fun y : ℝ ↦ (remainder (-((x : ℂ)/2)^2) (y : ℂ)).re) _ z
    exact hd.real_of_complex
  have hqR : ‖-((x : ℂ)/2)^2‖ / (a/2) = x^2/(2*a) := by
    rw [norm_neg, norm_square_argument hx]
    field_simp
    <;> ring
  have hRratio : x^2/(2*a) ≤ 1/2 := by
    rw [show x^2/(2*a) = (x^2/a)/2 by ring]
    linarith
  have hR := norm_remainder_le hδ hzδ.le (by rw [hqR]; linarith)
  rw [hqR] at hR
  have hRb : |realR x z| ≤ 1/4 := by
    have h := (Complex.abs_re_le_norm (R x z)).trans
      (hR.trans (ratio_le_two_mul (by positivity) hRratio))
    change |realR x z| ≤ 2*(x^2/(2*a)) at h
    have he : 2*(x^2/(2*a)) = x^2/a := by ring
    rw [he] at h
    linarith
  have hD := norm_remainderDeriv_le hδ hzδ.le (by rw [hw]; linarith)
  rw [hw] at hD
  have hDb : |deriv (realR x) z| ≤ 1/4 := by
    rw [hdr.deriv]
    have h := (Complex.abs_re_le_norm _).trans
      (hD.trans (mul_le_mul_of_nonneg_left (ratio_le_two_mul hq hqhalf) (by positivity)))
    have he : (a/2)⁻¹ * (2*(x^2/a)) = 4*x^2/a^2 := by field_simp; ring
    rw [he] at h
    have hh : 4*x^2/a^2 ≤ 1/4 := (div_le_iff₀ (sq_pos_of_pos ha)).mpr (by nlinarith)
    exact h.trans hh
  exact ⟨hRb, hDb, hdr.differentiableAt.hasDerivAt⟩

lemma besselJ_eq_ofReal_full {x z : ℝ} (hx : 0 ≤ x) (hz : -1 < z) :
    Complex.besselJ z x = (J x z : ℂ) := by
  rw [besselJ_eq_prefactor_mul_remainder (by simpa using hz)]
  change ((x : ℂ)/2)^(z : ℂ) / Complex.Gamma ((z : ℂ)+1) * (1+R x z) = _
  rw [R_eq_ofReal]
  have hpow := Complex.ofReal_cpow (show 0 ≤ x / 2 by positivity) z
  push_cast at hpow
  rw [← hpow]
  simp only [J, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one]
  rw [show (z : ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]

lemma exp_logJ_fixed {a x z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hz : -1+a ≤ z)
    (hx : 0 < x) (hsmall : x^2 ≤ a^2/1000) : Real.exp (logJ x z) = J x z := by
  have hR := (fixed_remainder_bounds ha ha1 hz hx.le hsmall).1
  have hRpos : 0 < 1 + realR x z := by have h := (abs_le.mp hR).1; linarith
  rw [logJ, Real.exp_add, Real.exp_sub, logGamma, Real.exp_log
    (Real.Gamma_pos_of_pos (by linarith)), Real.exp_log hRpos]
  rw [J, Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm z (Real.log (x/2))]

lemma hasDerivAt_logJ_fixed {a x z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hz : -1+a ≤ z)
    (hx : 0 < x) (hsmall : x^2 ≤ a^2/1000) :
    HasDerivAt (logJ x)
      (Real.log (x/2) - psi (z+1) + deriv (realR x) z / (1+realR x z)) z := by
  have hR := fixed_remainder_bounds ha ha1 hz hx.le hsmall
  have hRpos : 0 < 1 + realR x z := by have h := (abs_le.mp hR.1).1; linarith
  have hg := (differentiableAt_logGamma (s:=z+1) (by linarith)).hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hl := ((hR.2.2.const_add 1).log hRpos.ne')
  change HasDerivAt (fun y : ℝ ↦ y*Real.log (x/2)-logGamma (y+1)+Real.log (1+realR x y)) _ z
  convert! (((hasDerivAt_id z).mul_const (Real.log (x/2))).sub hg).add hl using 1
  simp [psi]

lemma fixed_J_order_comparison {r x : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) (hx : 0 < x)
    (hsmall : x^2 ≤ (1-2*r)^2/1000)
    (hlog : Real.log (x/2) ≤ -(|psi (1-2*r)|+2)) :
    J x (2*r) ≤ Real.exp (-2*r)*J x (-2*r) := by
  let a := 1-2*r
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hder (z : ℝ) (hz : z ∈ Icc (-2*r) (2*r)) : deriv (logJ x) z ≤ -1/2 := by
    have hza : -1+a ≤ z := by dsimp [a]; linarith [hz.1]
    rw [(hasDerivAt_logJ_fixed ha ha1 hza hx hsmall).deriv]
    have hR := fixed_remainder_bounds ha ha1 hza hx.le hsmall
    have hRpos : 0 < 1+realR x z := by have h := (abs_le.mp hR.1).1; linarith
    have hslope : deriv (realR x) z / (1+realR x z) ≤ 1/2 := by
      apply (div_le_iff₀ hRpos).mpr
      have hl := (abs_le.mp hR.1).1
      have hd := (abs_le.mp hR.2.1).2
      linarith
    have hpsi := monotoneOn_psi (show a ∈ Ioi 0 from ha)
      (show z+1 ∈ Ioi 0 by change 0 < z+1; linarith) (by linarith : a ≤ z+1)
    have hab := neg_abs_le (psi a)
    dsimp [a] at hpsi hab
    linarith
  have hmono : AntitoneOn (fun z : ℝ ↦ logJ x z+z/2) (Icc (-2*r) (2*r)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    · intro z hz
      have hz' : -1+a ≤ z := by dsimp [a]; linarith [hz.1]
      exact (((hasDerivAt_logJ_fixed ha ha1 hz' hx hsmall).add
        ((hasDerivAt_id z).div_const 2)).continuousAt).continuousWithinAt
    · intro z hz
      have hz' : -1+a ≤ z := by dsimp [a]; linarith [(interior_subset hz).1]
      exact ((hasDerivAt_logJ_fixed ha ha1 hz' hx hsmall).add
        ((hasDerivAt_id z).div_const 2)).hasDerivWithinAt
    · intro z hz
      have h := hder z (interior_subset hz)
      have hz' : -1+a ≤ z := by dsimp [a]; linarith [(interior_subset hz).1]
      rw [(hasDerivAt_logJ_fixed ha ha1 hz' hx hsmall).deriv] at h
      linarith
  have hh := hmono (show -2*r ∈ Icc (-2*r) (2*r) by constructor <;> linarith)
    (show 2*r ∈ Icc (-2*r) (2*r) by constructor <;> linarith) (by linarith : -2*r ≤ 2*r)
  have he := Real.exp_le_exp.mpr (show logJ x (2*r) ≤ -2*r+logJ x (-2*r) by linarith)
  rw [Real.exp_add, exp_logJ_fixed ha ha1 (by dsimp [a]; linarith) hx hsmall,
    exp_logJ_fixed ha ha1 (by dsimp [a]; linarith) hx hsmall] at he
  exact he

end
end Erdos287.ClassicalDI.Bessel

namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselSeries Erdos287.BesselOrder Erdos287.BesselTransform
open MeasureTheory Set Filter
open scoped Topology

lemma sin_exceptional_pos_full {r : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) :
    0 < Real.sin (Real.pi*r) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

lemma cos_exceptional_pos_full {r : ℝ} (hr : 0 ≤ r) (hrhalf : r < 1/2) :
    0 < Real.cos (Real.pi*r) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

lemma sameSignKernel_exceptional_full {x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hrhalf : r < 1/2) :
    sameSignKernel ((r : ℂ)*Complex.I) x =
      (-(Real.pi/(2*Real.sin (Real.pi*r)))*(J x (-2*r)-J x (2*r)) : ℝ) := by
  have hord₁ : 2*Complex.I*((r : ℂ)*Complex.I) = ((-2*r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2*Complex.I*((r : ℂ)*Complex.I) = ((2*r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ)*((r : ℂ)*Complex.I)) =
      (Real.sin (Real.pi*r) : ℂ)*Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hsin : (Real.sin (Real.pi*r) : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (sin_exceptional_pos_full hr hrhalf).ne'
  have ht0 : (r : ℂ)*Complex.I≠0 := mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
  rw [sameSignKernel, if_neg ht0, hord₁, hord₂, hsinh,
    besselJ_eq_ofReal_full hx.le (by linarith : -1 < -2*r),
    besselJ_eq_ofReal_full hx.le (by linarith : -1 < 2*r)]
  push_cast
  field_simp [hsin, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma fixed_J_order_difference_lower {r x : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) (hx : 0 < x)
    (hsmall : x^2 ≤ (1-2*r)^2/1000)
    (hlog : Real.log (x/2) ≤ -(|psi (1-2*r)|+2)) :
    r*(2/x)^(2*r)/(2*Real.Gamma (1-2*r)) ≤ J x (-2*r)-J x (2*r) := by
  let a := 1-2*r
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hR := (fixed_remainder_bounds ha ha1 (show -1+a ≤ -2*r by dsimp [a]; linarith) hx.le hsmall).1
  have hpow : (x/2)^(-2*r) = (2/x)^(2*r) := by
    rw [show -2*r = -(2*r) by ring, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hJ : (2/x)^(2*r)/(2*Real.Gamma a) ≤ J x (-2*r) := by
    rw [J, hpow]
    rw [show -2*r+1 = a by dsimp [a]; ring]
    have hRl := (abs_le.mp hR).1
    have hp := Real.rpow_nonneg (show 0 ≤ 2/x by positivity) (2*r)
    apply (div_le_iff₀ (mul_pos (by norm_num) hG)).mpr
    field_simp [hG.ne']
    have hRl' : -(1/4 : ℝ) ≤ realR x (-(2*r)) := by simpa only [neg_mul] using hRl
    nlinarith
  have hcomp := fixed_J_order_comparison hr hrhalf hx hsmall hlog
  have he : r ≤ 1-Real.exp (-2*r) := by
    have hlin := Real.add_one_le_exp (2*r)
    have hp : 0 < 1+2*r := by linarith
    have hi : Real.exp (-2*r) ≤ 1/(1+2*r) := by
      rw [show -2*r = -(2*r) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hp (by linarith)
    have hq : 1/(1+2*r) ≤ 1-r := (div_le_iff₀ hp).mpr (by nlinarith)
    linarith
  have hp : 0 ≤ (2/x)^(2*r)/(2*Real.Gamma a) := by positivity
  have hm := mul_le_mul_of_nonneg_right hJ (show 0 ≤ 1-Real.exp (-2*r) by linarith)
  have hm' := mul_le_mul_of_nonneg_left he hp
  calc
    r*(2/x)^(2*r)/(2*Real.Gamma a) = ((2/x)^(2*r)/(2*Real.Gamma a))*r := by ring
    _ ≤ ((2/x)^(2*r)/(2*Real.Gamma a))*(1-Real.exp (-2*r)) := hm'
    _ ≤ J x (-2*r)*(1-Real.exp (-2*r)) := hm
    _ ≤ J x (-2*r)-J x (2*r) := by linarith

lemma exists_fixed_kernel_lower {r : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x, 0 < x → x ≤ x₀ →
      (2/x)^(2*r)/(8*Real.Gamma (1-2*r)) ≤ -(sameSignKernel ((r : ℂ)*Complex.I) x).re := by
  let a := 1-2*r
  let C := |psi a|+2
  let x₀ := min (a/100) (2*Real.exp (-C))
  have ha : 0 < a := by dsimp [a]; linarith
  have hx₀ : 0 < x₀ := lt_min (by positivity) (by positivity)
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx hxx
  have hsmall : x^2 ≤ a^2/1000 := by
    have h := hxx.trans (min_le_left _ _)
    have hs := sq_le_sq₀ hx.le (show 0 ≤ a/100 by positivity) |>.mpr h
    nlinarith
  have hlog : Real.log (x/2) ≤ -C := by
    have h := hxx.trans (min_le_right _ _)
    have hh := Real.log_le_log (show 0 < x/2 by positivity) (show x/2 ≤ Real.exp (-C) by linarith)
    simpa only [Real.log_exp] using hh
  have hdiff := fixed_J_order_difference_lower hr hrhalf hx hsmall hlog
  have hs := sin_exceptional_pos_full hr hrhalf
  have hcoef : 0 < Real.pi/(2*Real.sin (Real.pi*r)) := by positivity
  have hc : (1/2 : ℝ) ≤ Real.pi/(2*Real.sin (Real.pi*r))*r := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.sin (Real.pi*r))).mpr
    nlinarith [Real.sin_le (show 0 ≤ Real.pi*r by positivity)]
  rw [sameSignKernel_exceptional_full hx hr hrhalf, Complex.ofReal_re]
  have hm := mul_le_mul_of_nonneg_left hdiff hcoef.le
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hp := Real.rpow_nonneg (show 0 ≤ 2/x by positivity) (2*r)
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ (2/x)^(2*r)/(2*Real.Gamma a) by positivity)
  change (2/x)^(2*r)/(8*Real.Gamma a) ≤ _
  calc
    (2/x)^(2*r)/(8*Real.Gamma a) = (1/4)*((2/x)^(2*r)/(2*Real.Gamma a)) := by ring
    _ ≤ (1/2)*((2/x)^(2*r)/(2*Real.Gamma a)) := by
      nlinarith [div_nonneg hp (show 0 ≤ 2*Real.Gamma a by positivity)]
    _ ≤ (Real.pi/(2*Real.sin (Real.pi*r)))*r*((2/x)^(2*r)/(2*Real.Gamma a)) := hh
    _ = (Real.pi/(2*Real.sin (Real.pi*r)))*(r*(2/x)^(2*r)/(2*Real.Gamma a)) := by ring
    _ ≤ (Real.pi/(2*Real.sin (Real.pi*r)))*(J x (-2*r)-J x (2*r)) := hm
    _ = _ := by ring

lemma besselDifference_eq_ofReal_full {x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hrhalf : r < 1/2) :
    Complex.besselJ (-2*r : ℝ) x-Complex.besselJ (2*r : ℝ) x = (besselDifference r x : ℂ) := by
  rw [besselJ_eq_ofReal_full hx.le (by linarith : -1 < -2*r),
    besselJ_eq_ofReal_full hx.le (by linarith : -1 < 2*r)]
  unfold besselDifference
  rw [besselJ_eq_ofReal_full hx.le (by linarith : -1 < -2*r),
    besselJ_eq_ofReal_full hx.le (by linarith : -1 < 2*r)]
  simp

end
end Erdos287.ClassicalDI.Bessel

namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open Erdos287.BesselSeries Erdos287.BesselOrder Erdos287.BesselTransform
open MeasureTheory Set Filter
open scoped Topology

lemma eventually_source_transform_lower {r : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y,
      c*Y^(2*r) ≤
        -(Erdos287.BesselTransform.sameSignTransform (sourceLogTest Y hY).physical
          ((r : ℂ)*Complex.I)/(Real.cos (Real.pi*r) : ℂ)).re := by
  obtain ⟨x₀,hx₀,hkernel⟩ := exists_fixed_kernel_lower hr hrhalf
  let c := 1/(8*Real.Gamma (1-2*r))
  have hΓ : 0 < Real.Gamma (1-2*r) := Real.Gamma_pos_of_pos (by linarith)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2/x₀)] with Y hYY
  intro hY
  let g := sourceLogTest Y hY
  have hmass : (∫ u : ℝ, (g.profile u).re)=1 := by
    change (∫ u : ℝ, logDensity (u+Real.log (1000*Y)))=1
    rw [integral_add_right_eq_self, integral_logDensity]
  have hi := integrable_sameSignKernel_nonzero g
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero)
  have hlo : c*Y^(2*r) ≤
      -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I)).re := by
    calc
      _ = ∫ u : ℝ, (c*Y^(2*r))*(g.profile u).re := by rw [integral_const_mul,hmass,mul_one]
      _ ≤ ∫ u : ℝ, -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)*g.profile u).re := by
        apply integral_mono (g.integrable.re.const_mul _) hi.re.neg
        intro u
        change (c*Y^(2*r))*(g.profile u).re ≤ -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)*g.profile u).re
        by_cases hu : g.profile u=0
        · simp only [hu,Complex.zero_re,mul_zero,neg_zero,le_refl]
        · have hp : phi Y (Real.exp u)≠0 := by
            simp only [phi,ite_eq_left (Real.exp_pos u),Real.log_exp]
            change logDensity (u+Real.log (1000*Y))≠0
            intro hh
            apply hu
            simp only [g,sourceLogTest,hh,Complex.ofReal_zero]
          have hsupport := phi_support_small hY hp
          have hYx : Y*Real.exp u ≤ 2 := by linarith [hsupport.2.2.2]
          have hxcut : Real.exp u ≤ x₀ := by
            have hY0 : 0 < Y := by linarith
            have hYY' := (div_le_iff₀ hx₀).mp hYY
            nlinarith
          have hk := hkernel (Real.exp u) (Real.exp_pos u) hxcut
          have hpow := Real.rpow_le_rpow (show 0 ≤ Y by linarith)
            ((le_div_iff₀ (Real.exp_pos u)).mpr hYx) (show 0 ≤ 2*r by linarith)
          have hscale : c*Y^(2*r) ≤ (2/Real.exp u)^(2*r)/(8*Real.Gamma (1-2*r)) := by
            dsimp [c]
            simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using div_le_div_of_nonneg_right hpow (by positivity : 0 ≤ 8*Real.Gamma (1-2*r))
          have h := mul_le_mul_of_nonneg_right (hscale.trans hk)
            (logDensity_nonneg (u+Real.log (1000*Y)))
          simpa only [g,sourceLogTest,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
            mul_zero,sub_zero,neg_mul] using h
      _ = _ := by
        rw [integral_neg,sameSignTransform_eq_logIntegral]
        exact congrArg Neg.neg (integral_re hi)
  rw [Complex.div_ofReal_re,← neg_div]
  apply hlo.trans
  apply (le_div_iff₀ (cos_exceptional_pos_full hr.le hrhalf)).mpr
  have hn : 0 ≤ -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I)).re :=
    (by positivity : 0 ≤ c*Y^(2*r)).trans hlo
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi*r)) hn

end
end Erdos287.ClassicalDI.Bessel
