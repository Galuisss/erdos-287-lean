module

public import Erdos287.MaassPoincare.ZeroMode.LogCoordinates

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

namespace ZeroMode

lemma cauchyData_of_contDiff {c : ℝ → ℂ} (hc : ContDiffOn ℝ 2 c (Ioi (0 : ℝ))) {d : ℝ}
    (hode : ∀ y, 0 < y → iteratedDeriv 2 c y = (((d / y ^ 2 : ℝ) : ℂ) * c y)) :
    (∀ y, 0 < y → HasDerivAt c (deriv c y) y) ∧
      (∀ y, 0 < y → HasDerivAt (deriv c) (((d / y ^ 2 : ℝ) : ℂ) * c y) y) := by
  have hd : ContDiffOn ℝ 1 (deriv c) (Ioi (0 : ℝ)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hc).2.2
  constructor
  · intro y hy
    exact ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  · intro y hy
    have hh := ((hd.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    rw [iteratedDeriv_two_eq] at hode
    rwa [hode y hy] at hh

end ZeroMode

/-- The actual zero Fourier mode of a regular surface eigenvector has a true logarithmic-height
profile solving the positive-frequency constant-coefficient equation in ordinary half-line `L²`. -/
lemma surfaceEigenvector_zeroMode_log_profile {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (k : ℝ)
    (heig : surfaceLaplacian hN u = ((1 / 4 + k ^ 2 : ℝ) : ℂ) • u.val) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) 0 y = c y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 c y = (((-(1 / 4 + k ^ 2) / y ^ 2 : ℝ) : ℂ) * c y)) ∧
      ContDiff ℝ 2 (ZeroMode.logProfile c) ∧
      IntegrableOn (fun t : ℝ => ‖ZeroMode.logProfile c t‖ ^ 2) (Ici (0 : ℝ)) ∧
      ∀ t : ℝ, deriv (deriv (ZeroMode.logProfile c)) t =
        (((-k ^ 2 : ℝ) : ℂ) * ZeroMode.logProfile c t) := by
  obtain ⟨c, hc, hae, hode, htail⟩ := surfaceEigenvector_fourier_exists_regular hN u (1 / 4 + k ^ 2) heig 0
  have hzeroODE : ∀ y, 0 < y → iteratedDeriv 2 c y =
      (((-(1 / 4 + k ^ 2) / y ^ 2 : ℝ) : ℂ) * c y) := by
    intro y hy
    rw [hode y hy]
    congr 1
    simp only [Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
    congr 1
    ring
  obtain ⟨hcd, hcdd⟩ := ZeroMode.cauchyData_of_contDiff hc hzeroODE
  refine ⟨c, hc, hae, hzeroODE, ZeroMode.logProfile_contDiff hc,
    ZeroMode.logProfile_integrable_sq (htail 1 (by norm_num)), fun t => ?_⟩
  have he : -(1 / 4 + k ^ 2) + 1 / 4 = -k ^ 2 := by ring
  simpa only [he] using ZeroMode.logProfile_secondDeriv (-(1 / 4 + k ^ 2)) hcd hcdd t

end Erdos287.MaassPoincare
