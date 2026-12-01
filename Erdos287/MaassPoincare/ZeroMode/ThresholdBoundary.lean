module

public import Erdos287.MaassPoincare.ZeroMode.ThresholdTail
public import Erdos287.MaassPoincare.ZeroMode.Boundary

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

namespace ZeroMode

lemma threshold_eq_zero_of_contDiff {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi (0 : ℝ)))
    (hode : ∀ y, 0 < y → iteratedDeriv 2 c y = (((-1 / 4 / y ^ 2 : ℝ) : ℂ) * c y))
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) :
    ∀ y, 0 < y → c y = 0 := by
  have hd : ContDiffOn ℝ 1 (deriv c) (Ioi (0 : ℝ)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hc).2.2
  apply threshold_eq_zero (cp := deriv c) ?_ ?_ hL2
  · intro y hy
    exact ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  · intro y hy
    have hh := ((hd.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    rw [iteratedDeriv_two_eq] at hode
    rwa [hode y hy] at hh

end ZeroMode

/-- A genuine `L²` eigenvector at the spectral threshold has zero actual horocycle constant term.
The true weighted tail eliminates both repeated-root Euler branches. -/
lemma surfaceEigenvector_zeroMode_threshold {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain)
    (heig : surfaceLaplacian hN u = ((1 / 4 : ℝ) : ℂ) • u.val) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) 0 y = 0 := by
  obtain ⟨c, hc, hae, hode, htail⟩ := surfaceEigenvector_fourier_exists_regular hN u (1 / 4) heig 0
  have hzeroODE : ∀ y, 0 < y → iteratedDeriv 2 c y = (((-1 / 4 / y ^ 2 : ℝ) : ℂ) * c y) := by
    intro y hy
    rw [hode y hy]
    congr 1
    simp only [Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
    congr 1
    ring
  have hzero := ZeroMode.threshold_eq_zero_of_contDiff hc hzeroODE (htail 1 (by norm_num))
  filter_upwards [hae] with y hy
  intro hypos
  exact (hy hypos).trans (hzero y hypos)

end Erdos287.MaassPoincare
