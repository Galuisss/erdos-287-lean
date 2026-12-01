import Erdos287.RootDistributionReduction.ModerateTypeI.JointLogBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail
import Mathlib.Analysis.Complex.RealDeriv

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped ContDiff SchwartzMap FourierTransform

def typeILogWindow (r : ℕ) (w L R s : ℝ) : ℝ := typeILongCutoff r w L R (Real.exp s)

theorem typeILogWindow_contDiff (r : ℕ) (w L R : ℝ) : ContDiff ℝ ∞ (typeILogWindow r w L R) :=
  (typeILongCutoff_contDiff r w L R).comp Real.contDiff_exp

theorem typeILogWindow_tsupport (r : ℕ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    tsupport (typeILogWindow r w L R) ⊆ Icc (Real.log L) (Real.log R) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  have hls : L < Real.exp s := lt_of_not_ge (fun hh ↦ hs (typeILongCutoff_zero_left r hw hh))
  have hrs : Real.exp s < R := lt_of_not_ge (fun hh ↦ hs (typeILongCutoff_zero_right r hw hh))
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log hL hls.le
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos s) hrs.le

theorem typeILogWindow_hasCompactSupport (r : ℕ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    HasCompactSupport (typeILogWindow r w L R) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (typeILogWindow_tsupport r hw hL hR)

def typeILogWindowSchwartz (r : ℕ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) : 𝓢(ℝ, ℂ) :=
  ((typeILogWindow_hasCompactSupport r hw hL hR).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (typeILogWindow_contDiff r w L R))

@[simp] theorem typeILogWindowSchwartz_apply (r : ℕ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (s : ℝ) :
    typeILogWindowSchwartz r hw hL hR s = (typeILongCutoff r w L R (Real.exp s) : ℂ) := rfl

theorem typeILogWindowSchwartz_inversion (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (s : ℝ) :
    (typeILongCutoff r w L R (Real.exp s) : ℂ) =
      ∫ t : ℝ, Complex.exp ((2 * Real.pi * (t * s) : ℝ) * Complex.I) *
        (𝓕 (typeILogWindowSchwartz r hw hL hR)) t := by
  let f := typeILogWindowSchwartz r hw hL hR
  have h := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g s) (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa only [RCLike.inner_apply, conj_trivial, smul_eq_mul, f,
    typeILogWindowSchwartz_apply, mul_assoc, mul_comm, mul_left_comm] using h.symm

theorem typeILogWindowSchwartz_mellin_inversion (r : ℕ) {w L R u : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (hu : 0 < u) :
    (typeILongCutoff r w L R u : ℂ) =
      ∫ t : ℝ, Complex.exp ((2 * Real.pi * (t * Real.log u) : ℝ) * Complex.I) *
        (𝓕 (typeILogWindowSchwartz r hw hL hR)) t := by
  simpa only [Real.exp_log hu] using typeILogWindowSchwartz_inversion r hw hL hR (Real.log u)

theorem typeILogWindowSchwartz_integrable (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    Integrable (fun t : ℝ ↦ (𝓕 (typeILogWindowSchwartz r hw hL hR)) t) :=
  (𝓕 (typeILogWindowSchwartz r hw hL hR) : 𝓢(ℝ, ℂ)).integrable

theorem typeILogWindowSchwartz_derivative_zero_outside (r j : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) {s : ℝ} (hs : s ∉ Icc (Real.log L) (Real.log R)) :
    iteratedDeriv j (typeILogWindowSchwartz r hw hL hR : ℝ → ℂ) s = 0 := by
  have ht : tsupport (typeILogWindowSchwartz r hw hL hR : ℝ → ℂ) ⊆ Icc (Real.log L) (Real.log R) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    apply typeILogWindow_tsupport r hw hL hR
    apply subset_closure
    intro he
    exact hx (by change (typeILogWindow r w L R x : ℂ) = 0; rw [he, Complex.ofReal_zero])
  have hn : s ∉ tsupport (typeILogWindowSchwartz r hw hL hR : ℝ → ℂ) := fun h ↦ hs (ht h)
  have hz : iteratedFDeriv ℝ j (typeILogWindowSchwartz r hw hL hR : ℝ → ℂ) s = 0 :=
    Function.notMem_support.mp (fun h ↦ hn (support_iteratedFDeriv_subset j h))
  rw [iteratedDeriv_eq_iteratedFDeriv, hz]
  rfl

end

end Erdos287.PairPrimeMoment
