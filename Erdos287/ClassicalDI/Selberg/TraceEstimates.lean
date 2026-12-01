import Erdos287.ClassicalDI.Selberg.NativeIntegral
import Erdos287.SpectralProbe.SurfaceDecay
import Erdos287.SpectralProbe.SameSignRegularBound
import Erdos287.SpectralProbe.HolomorphicMatrixBound

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma native_regular_multiplier_bound {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {e : ℝ} (he : 1/4 ≤ e) :
    ‖sameSignPositiveMultiplier g e‖ ≤
      (Real.exp 200*(1+Real.log (2*Y))*derivativeBudget g)*decayingRegularSurfaceWeight e := by
  rw [sameSignPositiveMultiplier,ite_eq_left he,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hh := div_le_div_of_nonneg_right (sameSignTransform_real_upper g hY
    (t:=Real.sqrt (e-1/4))) (Real.cosh_pos (Real.pi*Real.sqrt (e-1/4))).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  ring

lemma singleton_decaying_regular_mass {N : ℕ} (hN : 0 < N) (U : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ e in Icc (1/4 : ℝ) U, decayingRegularSurfaceWeight e
      ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))) ≤
      Real.exp 301000*(1+(n : ℝ)/N) := by
  let I : Finset ℤ := {(n : ℤ)}
  have hI : ∀ m∈I, m≠0 := by
    intro m hm
    have he : m=(n : ℤ) := Finset.mem_singleton.mp hm
    rw [he]
    exact_mod_cast hn.ne'
  have hb : ∀ m∈I, (m.natAbs : ℝ) ≤ 2*(n : ℝ) := by
    intro m hm
    have he : m=(n : ℤ) := Finset.mem_singleton.mp hm
    rw [he,Int.natAbs_natCast]
    norm_cast
    omega
  have h := fixed_regular_decaying_surface_large_sieve hN U I (fun _=>1) (by exact_mod_cast hn : 0 < (n : ℝ)) hI hb
  simp only [map_one] at h
  rw [bandCoefficientVector_singleton hN U _ (by exact_mod_cast hn.ne') hI] at h
  simpa only [I,Finset.sum_singleton,norm_one,one_pow,mul_one] using h

lemma native_regular_integral_abs_bound {N : ℕ} (hN : 0 < N) {U : ℝ} (hU : 0 ≤ U)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {n : ℕ} (hn : 0 < n) :
    |∫ e in Icc (1/4 : ℝ) U, (sameSignPositiveMultiplier g e).re
      ∂surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))| ≤
      Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget g*(1+(n : ℝ)/N) := by
  let μ := surfaceSpectralMeasure hN (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))
  let C := Real.exp 200*(1+Real.log (2*Y))*derivativeBudget g
  have hC : 0 ≤ C := by dsimp [C]; have h := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2*Y); have hD := derivativeBudget_nonneg g; positivity
  have hi := (bandRadialCoefficient_native_integrable hN hU g hY (n : ℤ) (by exact_mod_cast hn.ne')).re
  have hiD := integrable_decayingRegularSurfaceWeight μ
  calc
    _ ≤ ∫ e in Icc (1/4 : ℝ) U, |(sameSignPositiveMultiplier g e).re| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ e in Icc (1/4 : ℝ) U, C*decayingRegularSurfaceWeight e ∂μ := by
      apply setIntegral_mono_on hi.abs.integrableOn (hiD.const_mul C).integrableOn measurableSet_Icc
      intro e he
      exact (Complex.abs_re_le_norm _).trans (native_regular_multiplier_bound g hY he.1)
    _ = C*(∫ e in Icc (1/4 : ℝ) U, decayingRegularSurfaceWeight e ∂μ) := integral_const_mul _ _
    _ ≤ C*(Real.exp 301000*(1+(n : ℝ)/N)) :=
      mul_le_mul_of_nonneg_left (singleton_decaying_regular_mass hN U hn) hC
    _ = _ := by
      dsimp [C]
      rw [show Real.exp (301200 : ℝ)=Real.exp 200*Real.exp 301000 by rw [← Real.exp_add]; norm_num]
      ring

lemma native_holomorphic_abs_bound {N : ℕ} [NeZero N] {Y : ℝ} (g : LogTest Y)
    {n : ℕ} (hn : 0 < n) :
    ‖neumannHolomorphicSpectrum g N n n‖ ≤ 400*derivativeBudget g*(1+(n : ℝ)/N) := by
  have h := neumannHolomorphicSpectrum_bilinear_bound (N:=N) g ({n} : Finset ℕ) (fun _=>1) (fun _=>1)
    (by exact_mod_cast hn : 0 < (n : ℝ))
    (by intro m hm; rw [Finset.mem_singleton.mp hm]; exact hn)
    (by intro m hm; rw [Finset.mem_singleton.mp hm]; norm_cast; omega)
  simpa only [Finset.sum_singleton,map_one,mul_one,one_mul,norm_one,one_pow,Real.sqrt_one] using h

end
end Erdos287.ClassicalDI.Selberg
