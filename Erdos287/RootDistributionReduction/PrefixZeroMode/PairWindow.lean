import Erdos287.RootDistributionReduction.PrefixZeroMode.PhysicalRatio

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap ContDiff

def pairProductCutoff (rPhi r : ℕ) (M w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (m n : ℕ) (u : ℝ) : ℝ :=
  DICutoff.phi rPhi (u / M) * typeILongCutoff r w₁ L₁ R₁ (u * m) *
    typeILongCutoff r w₂ L₂ R₂ (u * n)

theorem pairProductCutoff_contDiff (rPhi r : ℕ) (M w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (m n : ℕ) :
    ContDiff ℝ ∞ (pairProductCutoff rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ m n) :=
  (((DICutoff.phi_contDiff rPhi).comp (contDiff_id.div_const M)).mul
    ((typeILongCutoff_contDiff r w₁ L₁ R₁).comp (contDiff_id.mul contDiff_const))).mul
      ((typeILongCutoff_contDiff r w₂ L₂ R₂).comp (contDiff_id.mul contDiff_const))

theorem pairProductCutoff_zero (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (m n : ℕ) (u : ℝ) (hu : u < 0 ∨ 5 * M < u) :
    pairProductCutoff rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ m n u = 0 := by
  have hphi : DICutoff.phi rPhi (u / M) = 0 := by
    rcases hu with hu | hu
    · exact DICutoff.phi_eq_zero_left ((div_le_iff₀ hM).mpr (by linarith))
    · exact DICutoff.phi_eq_zero_right ((le_div_iff₀ hM).mpr hu.le)
  simp only [pairProductCutoff, hphi, zero_mul]

theorem pairProductCutoff_hasCompactSupport (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (m n : ℕ) :
    HasCompactSupport (pairProductCutoff rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ m n) := by
  apply (isCompact_Icc : IsCompact (Icc (0 : ℝ) (5 * M))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro u hu
  constructor
  · by_contra hh
    exact hu (pairProductCutoff_zero rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n u (Or.inl (lt_of_not_ge hh)))
  · by_contra hh
    exact hu (pairProductCutoff_zero rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n u (Or.inr (lt_of_not_ge hh)))

/-- The actual Phi times both original product windows, before either Mellin separation. -/
def pairProductSchwartz (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (m n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((pairProductCutoff_hasCompactSupport rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n).comp_left
    Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (pairProductCutoff_contDiff rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ m n))

@[simp] theorem pairProductSchwartz_apply (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (m n : ℕ) (u : ℝ) :
    pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n u =
      (DICutoff.phi rPhi (u / M) : ℂ) * (typeILongCutoff r w₁ L₁ R₁ (u * m) : ℂ) *
        (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) := by
  change (pairProductCutoff rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ m n u : ℂ) = _
  simp only [pairProductCutoff, Complex.ofReal_mul]

theorem pairProductSchwartz_zero (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (m n Y : ℕ) (hY : 5 * M ≤ (Y : ℝ))
    (u : ℝ) (hu : u < 0 ∨ (Y : ℝ) < u) :
    pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n u = 0 := by
  change (pairProductCutoff rPhi r M w₁ L₁ R₁ w₂ L₂ R₂ m n u : ℂ) = 0
  rw [pairProductCutoff_zero rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n u
    (hu.imp id (fun hh ↦ hY.trans_lt hh)), Complex.ofReal_zero]

end

end Erdos287.PairPrimeMoment
