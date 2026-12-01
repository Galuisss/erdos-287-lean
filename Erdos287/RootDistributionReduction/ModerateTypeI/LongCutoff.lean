import Erdos287.DICutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped ContDiff SchwartzMap

/-- An inward smoothing of the exact Type I long interval. -/
def typeILongCutoff (r : ℕ) (w L R u : ℝ) : ℝ :=
  KernelIntegrals.averagedCutoff r ((L + w - u) / w) *
    KernelIntegrals.averagedCutoff r ((u - (R - w)) / w)

theorem typeILongCutoff_bounds (r : ℕ) (w L R u : ℝ) :
    0 ≤ typeILongCutoff r w L R u ∧ typeILongCutoff r w L R u ≤ 1 := by
  have hl := KernelIntegrals.averagedCutoff_bounds r ((L + w - u) / w)
  have hr := KernelIntegrals.averagedCutoff_bounds r ((u - (R - w)) / w)
  exact ⟨mul_nonneg hl.1 hr.1, (mul_le_mul hl.2 hr.2 hr.1 (by norm_num)).trans_eq (by norm_num)⟩

theorem typeILongCutoff_contDiff (r : ℕ) (w L R : ℝ) : ContDiff ℝ ∞ (typeILongCutoff r w L R) := by
  exact ((KernelIntegrals.averagedCutoff_contDiff r).comp
    ((contDiff_const.sub contDiff_id).div_const w)).mul
    ((KernelIntegrals.averagedCutoff_contDiff r).comp ((contDiff_id.sub contDiff_const).div_const w))

theorem typeILongCutoff_zero_left (r : ℕ) {w L R u : ℝ} (hw : 0 < w) (hu : u ≤ L) :
    typeILongCutoff r w L R u = 0 := by
  rw [typeILongCutoff, KernelIntegrals.averagedCutoff_eq_zero
    (r := r) (x := (L + w - u) / w) ((le_div_iff₀ hw).mpr (by linarith)), zero_mul]

theorem typeILongCutoff_zero_right (r : ℕ) {w L R u : ℝ} (hw : 0 < w) (hu : R ≤ u) :
    typeILongCutoff r w L R u = 0 := by
  rw [typeILongCutoff, KernelIntegrals.averagedCutoff_eq_zero
    (r := r) (x := (u - (R - w)) / w) ((le_div_iff₀ hw).mpr (by linarith)), mul_zero]

theorem typeILongCutoff_eq_one (r : ℕ) {w L R u : ℝ} (hw : 0 < w)
    (hL : L + w ≤ u) (hR : u ≤ R - w) : typeILongCutoff r w L R u = 1 := by
  rw [typeILongCutoff, KernelIntegrals.averagedCutoff_eq_one (r := r) (x := (L + w - u) / w)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
    KernelIntegrals.averagedCutoff_eq_one (r := r) (x := (u - (R - w)) / w)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), one_mul]

theorem typeILongCutoff_support (r : ℕ) {w L R : ℝ} (hw : 0 < w) :
    Function.support (typeILongCutoff r w L R) ⊆ Icc L R := by
  intro u hu
  constructor
  · by_contra hh
    exact hu (typeILongCutoff_zero_left r hw (le_of_not_ge hh))
  · by_contra hh
    exact hu (typeILongCutoff_zero_right r hw (le_of_not_ge hh))

theorem typeILongCutoff_hasCompactSupport (r : ℕ) {w L R : ℝ} (hw : 0 < w) :
    HasCompactSupport (typeILongCutoff r w L R) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (typeILongCutoff_support r hw) isClosed_Icc)

def typeILongSchwartz (r : ℕ) {w : ℝ} (hw : 0 < w) (L R : ℝ) : 𝓢(ℝ, ℂ) :=
  ((typeILongCutoff_hasCompactSupport r hw).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (typeILongCutoff_contDiff r w L R))

@[simp] theorem typeILongSchwartz_apply (r : ℕ) {w : ℝ} (hw : 0 < w) (L R u : ℝ) :
    typeILongSchwartz r hw L R u = (typeILongCutoff r w L R u : ℂ) := rfl

/-- The exact sharp-minus-smooth error is confined to the two original inward edge strips. -/
theorem typeILongCutoff_error_support (r : ℕ) {w L R u : ℝ} (hw : 0 < w)
    (he : (if L < u ∧ u ≤ R then (1 : ℝ) else 0) - typeILongCutoff r w L R u ≠ 0) :
    (L < u ∧ u ≤ L + w) ∨ (R - w < u ∧ u ≤ R) := by
  classical
  by_cases hI : L < u ∧ u ≤ R
  · by_cases hL : u ≤ L + w
    · exact Or.inl ⟨hI.1, hL⟩
    · right
      refine ⟨?_, hI.2⟩
      by_contra hR
      have hone := typeILongCutoff_eq_one r hw (le_of_not_ge hL) (not_lt.mp hR)
      exact he (by rw [ite_eq_left hI, hone, sub_self])
  · have hz : typeILongCutoff r w L R u = 0 := by
      by_cases hL : u ≤ L
      · exact typeILongCutoff_zero_left r hw hL
      · exact typeILongCutoff_zero_right r hw (by
          exact (lt_of_not_ge (fun huR ↦ hI ⟨lt_of_not_ge hL, huR⟩)).le)
    exact (he (by rw [ite_eq_right hI, hz, sub_self])).elim

end

end Erdos287.PairPrimeMoment
