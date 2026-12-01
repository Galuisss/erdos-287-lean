module

public import Erdos287.MaassPoincare.ZeroMode.Classification
public import Erdos287.MaassPoincare.ZeroMode.Tail

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

namespace ZeroMode

/-- The genuine square-integrable Euler zero mode has exactly the decaying power shape. -/
lemma eq_decaying_power {s : ℝ} (hs : 0 < s) {c cp : ℝ → ℂ}
    (hc : ∀ y, 0 < y → HasDerivAt c (cp y) y)
    (hcp : ∀ y, 0 < y → HasDerivAt cp
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) y)
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * power (1 / 2 - s) y := by
  obtain ⟨A, B, hAB⟩ := exists_power_combination hs.ne' hc hcp
  have hmodel : IntegrableOn (fun y : ℝ =>
      ‖(A * power (1 / 2 + s) y + B * power (1 / 2 - s) y) / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ)) := by
    apply hL2.congr
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [hAB y (lt_of_lt_of_le zero_lt_one hy)]
  have hA := growing_coefficient_eq_zero hs A B hmodel
  refine ⟨B, fun y hy => ?_⟩
  rw [hAB y hy, hA, zero_mul, zero_add]

/-- The complete actual complex Euler solution can be classified from `C²` regularity and its true
square-integrable weighted tail, with no separate derivative function supplied. -/
lemma exists_decaying_power_of_contDiff {s : ℝ} (hs : 0 < s) {c : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi (0 : ℝ)))
    (hode : ∀ y, 0 < y → iteratedDeriv 2 c y =
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y))
    (hL2 : IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici (1 : ℝ))) :
    ∃ ρ : ℂ, ∀ y, 0 < y → c y = ρ * power (1 / 2 - s) y := by
  have hd : ContDiffOn ℝ 1 (deriv c) (Ioi (0 : ℝ)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hc).2.2
  apply eq_decaying_power hs (cp := deriv c) ?_ ?_ hL2
  · intro y hy
    exact ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  · intro y hy
    have hh := ((hd.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    rw [iteratedDeriv_two_eq] at hode
    rwa [hode y hy] at hh

end ZeroMode

/-- The genuine zero horocycle coefficient of every actual subthreshold surface eigenvector has
only its square-integrable decaying Euler branch. This includes the constant mode at eigenvalue
zero, where the exponent is zero. -/
lemma surfaceEigenvector_zeroMode {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {s : ℝ} (hs : 0 < s)
    (heig : surfaceLaplacian hN u = ((1 / 4 - s ^ 2 : ℝ) : ℂ) • u.val) :
    ∃ ρ : ℂ, ∀ᵐ y : ℝ, 0 < y →
      heightFourierCoefficient (surfaceL2Lift u.val) 0 y = ρ * ZeroMode.power (1 / 2 - s) y := by
  obtain ⟨c, hc, hae, hode, htail⟩ :=
    surfaceEigenvector_fourier_exists_regular hN u (1 / 4 - s ^ 2) heig 0
  have hzeroODE : ∀ y, 0 < y → iteratedDeriv 2 c y =
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) := by
    intro y hy
    rw [hode y hy]
    congr 1
    simp only [Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
    congr 1
    ring
  obtain ⟨ρ, hρ⟩ := ZeroMode.exists_decaying_power_of_contDiff hs hc hzeroODE (htail 1 (by norm_num))
  refine ⟨ρ, ?_⟩
  filter_upwards [hae] with y hy
  intro hypos
  exact (hy hypos).trans (hρ y hypos)

end Erdos287.MaassPoincare
