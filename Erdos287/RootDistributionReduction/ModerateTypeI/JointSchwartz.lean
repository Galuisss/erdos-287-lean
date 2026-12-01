import Erdos287.RootDistributionReduction.ModerateTypeI.HBLongPoisson
import Erdos287.RootDistributionReduction.ModerateTypeI.JointBoundary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap ContDiff

theorem typeIHBLongSchwartz_hasCompactSupport (r : ℕ) {w : ℝ} (hw : 0 < w)
    (j i L R : ℕ) (hL : 0 < L) :
    HasCompactSupport (typeIHBLongSchwartz r hw j i L R hL : ℝ → ℂ) := by
  apply (isCompact_Icc : IsCompact (Icc (L : ℝ) (R : ℝ))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro u hu
  constructor
  · by_contra hh
    exact hu (typeIHBLongSchwartz_zero r hw j i L R hL (Or.inl (le_of_not_ge hh)))
  · by_contra hh
    exact hu (typeIHBLongSchwartz_zero r hw j i L R hL (Or.inr (le_of_not_ge hh)))

def typeIJointSchwartz (r : ℕ) {wM : ℝ} (hwM : 0 < wM) (wX : ℝ)
    (j i L R : ℕ) (hL : 0 < L) (X Y v : ℝ) : 𝓢(ℝ, ℂ) :=
  ((typeIHBLongSchwartz_hasCompactSupport r hwM j i L R hL).mul_right
    (f' := fun u ↦ (typeILongCutoff r wX X Y (u * v) : ℂ))).toSchwartzMap
      (((typeIHBLongSchwartz r hwM j i L R hL).smooth ⊤).mul
        (Complex.ofRealCLM.contDiff.comp ((typeILongCutoff_contDiff r wX X Y).comp
          (contDiff_id.mul contDiff_const))))

theorem typeIJointSchwartz_apply (r : ℕ) {wM : ℝ} (hwM : 0 < wM) (wX : ℝ)
    (j i L R : ℕ) (hL : 0 < L) (X Y v u : ℝ) :
    typeIJointSchwartz r hwM wX j i L R hL X Y v u =
      (if i = j + (j - 1) then (Real.log u : ℂ) else 1) *
        (typeIJointCutoff r wM wX L R X Y u v : ℂ) := by
  change typeIHBLongSchwartz r hwM j i L R hL u * (typeILongCutoff r wX X Y (u * v) : ℂ) = _
  rw [typeIHBLongSchwartz_apply, typeIJointCutoff, Complex.ofReal_mul, mul_assoc]

theorem typeIJointSchwartz_joint_contDiff (r : ℕ) {wM : ℝ} (hwM : 0 < wM) (wX : ℝ)
    (j i L R : ℕ) (hL : 0 < L) (X Y : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ typeIJointSchwartz r hwM wX j i L R hL X Y p.2 p.1) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
    typeIHBLongSchwartz r hwM j i L R hL p.1 * (typeILongCutoff r wX X Y (p.1 * p.2) : ℂ))
  exact (((typeIHBLongSchwartz r hwM j i L R hL).smooth ⊤).comp contDiff_fst).mul
    (Complex.ofRealCLM.contDiff.comp ((typeILongCutoff_contDiff r wX X Y).comp
      (contDiff_fst.mul contDiff_snd)))

end

end Erdos287.PairPrimeMoment
