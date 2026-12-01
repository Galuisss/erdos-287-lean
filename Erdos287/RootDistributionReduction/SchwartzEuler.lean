import Erdos287.DICutoff.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff LineDeriv

def schwartzCoordMul (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) f

theorem schwartzCoordMul_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzCoordMul f x = (x : ℂ) * f x := by
  have ht : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [schwartzCoordMul, SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]

def schwartzEuler (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  -(SchwartzMap.derivCLM ℂ ℂ (schwartzCoordMul f))

theorem schwartz_lineDeriv_one (f : 𝓢(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} f = SchwartzMap.derivCLM ℂ ℂ f := by
  ext x
  rfl

theorem schwartz_real_coord (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ inner ℝ x (1 : ℝ)) f = schwartzCoordMul f := by
  have ht : (fun x : ℝ ↦ inner ℝ x (1 : ℝ)).HasTemperateGrowth := by fun_prop
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  simp only [schwartzCoordMul_apply, Real.inner_apply, mul_one, Complex.real_smul]

theorem schwartz_fourier_deriv (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    deriv (⇑(𝓕 f : 𝓢(ℝ, ℂ))) t = -(2 * Real.pi * Complex.I) * 𝓕 (schwartzCoordMul f) t := by
  have hh := SchwartzMap.lineDerivOp_fourier_eq f (1 : ℝ)
  rw [schwartz_lineDeriv_one, schwartz_real_coord] at hh
  have hp := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g t) hh
  simpa only [SchwartzMap.derivCLM_apply, FourierTransform.fourier_smul, smul_apply, smul_eq_mul] using hp

theorem schwartz_fourier_derivative (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    𝓕 (SchwartzMap.derivCLM ℂ ℂ f) t =
      (2 * Real.pi * Complex.I) * (t : ℂ) * 𝓕 f t := by
  have hh := SchwartzMap.fourier_lineDerivOp_eq f (1 : ℝ)
  rw [schwartz_lineDeriv_one, schwartz_real_coord] at hh
  have hp := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g t) hh
  simpa only [SchwartzMap.smul_apply, schwartzCoordMul_apply, smul_eq_mul, mul_assoc] using hp

/-- The exact physical Euler operator for logarithmic Fourier derivatives. -/
theorem schwartzEuler_fourier (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    𝓕 (schwartzEuler f) t = (t : ℂ) * deriv (⇑(𝓕 f : 𝓢(ℝ, ℂ))) t := by
  rw [schwartzEuler, FourierTransform.fourier_neg, neg_apply, schwartz_fourier_derivative,
    schwartz_fourier_deriv]
  ring

theorem schwartzEuler_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzEuler f x = -(f x + (x : ℂ) * deriv f x) := by
  have he : (schwartzCoordMul f : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * f y :=
    funext (schwartzCoordMul_apply f)
  have hd := ((hasDerivAt_id x).ofReal_comp).mul (f.hasDerivAt x)
  change HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x at hd
  rw [schwartzEuler, neg_apply, SchwartzMap.derivCLM_apply, he, hd.deriv, one_mul]

theorem schwartzEuler_log_fourier (f : 𝓢(ℝ, ℂ)) (a : ℝ) (j : ℕ) (u : ℝ) :
    iteratedDeriv j (fun v : ℝ ↦ 𝓕 f (a * Real.exp v)) u =
      𝓕 ((schwartzEuler^[j]) f) (a * Real.exp u) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd := ((𝓕 ((schwartzEuler^[j]) f) : 𝓢(ℝ, ℂ)).hasDerivAt (a * Real.exp u)).scomp u
      ((Real.hasDerivAt_exp u).const_mul a)
    simp only [Function.comp_def] at hd
    rw [hd.deriv, Function.iterate_succ_apply', schwartzEuler_fourier]
    simp only [smul_eq_mul, Complex.real_smul, mul_comm]

end

end Erdos287.PairPrimeMoment
