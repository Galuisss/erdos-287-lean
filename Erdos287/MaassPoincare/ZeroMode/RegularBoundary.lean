module

public import Erdos287.MaassPoincare.ZeroMode.RegularProfile
public import Erdos287.ScalarODE.HarmonicL2

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

/-- Every genuine regular-spectrum `L²` eigenvector has zero actual constant term at cusp infinity.
The proof uses the exact logarithmic unitary coordinate and its ordinary half-line `L²` ODE. -/
lemma surfaceEigenvector_zeroMode_regular {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (k : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 + k ^ 2 : ℝ) : ℂ) • u.val) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) 0 y = 0 := by
  by_cases hk : k = 0
  · simp only [hk, zero_pow (by norm_num : 2 ≠ 0), add_zero] at heig
    exact surfaceEigenvector_zeroMode_threshold hN u heig
  · obtain ⟨c, hc, hae, hcODE, hg, hgL2, hgODE⟩ := surfaceEigenvector_zeroMode_log_profile hN u k heig
    have hprofile : ∀ t : ℝ, 0 < t → ZeroMode.logProfile c t = 0 :=
      ScalarODE.harmonic_L2_eq_zero (abs_pos.mpr hk) hg.contDiffOn
        (fun t _ => by simpa only [Complex.real_smul, sq_abs] using hgODE t) hgL2
    obtain ⟨hcd, hcdd⟩ := ZeroMode.cauchyData_of_contDiff hc hcODE
    have hzero := ZeroMode.eq_zero_of_logProfile_zero (-(1 / 4 + k ^ 2)) hcd hcdd hprofile
    filter_upwards [hae] with y hy
    intro hypos
    exact (hy hypos).trans (hzero y hypos)

/-- Exact constant-term vanishing for every actual `L²` surface eigenvector at or above the
continuous spectral threshold. -/
lemma surfaceEigenvector_zeroMode_of_ge_quarter {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 1 / 4 ≤ r)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) 0 y = 0 := by
  let k := Real.sqrt (r - 1 / 4)
  have hk : k ^ 2 = r - 1 / 4 := Real.sq_sqrt (sub_nonneg.mpr hr)
  have he : (1 / 4 : ℝ) + k ^ 2 = r := by rw [hk]; ring
  apply surfaceEigenvector_zeroMode_regular hN u k
  rwa [he]

end Erdos287.MaassPoincare
