import Erdos287.SpectralGap.Residual.HeckeMean
import Erdos287.SpectralGap.CuspSmoothFourier
import Erdos287.SpectralGap.MeasurableCuspFourier
import Erdos287.MaassPoincare.ZeroMode.Boundary
import Erdos287.TauCetiPort.Smooth.ClassicalEquation

namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual decaying-branch coefficient at height one in a genuine normalized cusp. -/
def cuspMeanCoefficient {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ)) : ℂ :=
  heightFourierCoefficient (modularCuspChart hN F g) 0 1

/-- The exact Euler equation for the true constant term of a smooth original eigenfunction. -/
lemma cuspMean_euler {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ))
    (r : ℝ) (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (heightFourierCoefficient (modularCuspChart hN F g) 0) y =
      ((((r ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (modularCuspChart hN F g) 0 y) := by
  have he := periodic_heightFourierCoefficient_laplacian
    (modularCuspChart_coordinateSmooth hN F g) (modularCuspChart_periodic hN F g) 0 hy
  have hLap : hyperbolicLaplacian (modularCuspChart hN F g) =
      fun z => ((1 / 4 - r ^ 2 : ℝ) : ℂ) * modularCuspChart hN F g z := by
    funext z
    rw [modularCuspChart_laplacian, hF]
    rfl
  rw [hLap, TauCetiPort.Smooth.heightFourierCoefficient_const_mul] at he
  simp only [Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_smul,
    zero_sub, Complex.real_smul, Complex.ofReal_pow] at he
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  push_cast at he
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp
  linear_combination 4 * he

/-- Every actual cusp mean has its genuine square-integrable Euler power, including residual
eigenfunctions and the eigenvalue-zero constant branch. -/
theorem cuspMean_eq_power {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (modularCuspChart hN F g) 0 y =
      cuspMeanCoefficient hN F g * ZeroMode.power (1 / 2 - r) y := by
  obtain ⟨ρ, hρ⟩ := ZeroMode.exists_decaying_power_of_contDiff hr
    ((heightFourierCoefficient_contDiffOn (modularCuspChart_coordinateSmooth hN F g) 0).of_le
      (by simp : (2 : ℕ∞ω) ≤ ∞))
    (fun y hy => cuspMean_euler hN F g r hF hy)
    (measurable_cusp_fourier_tail (modularCuspChart_coordinateSmooth hN F g).continuous.measurable
      0 zero_lt_one (normalized_cusp_square_mass_bound hN F g zero_lt_one).1).1
  have h1 : cuspMeanCoefficient hN F g = ρ := by
    simpa only [cuspMeanCoefficient, ZeroMode.power_one, mul_one] using hρ 1 zero_lt_one
  rw [h1]
  exact hρ y hy

/-- Height-one coefficients detect exactly the full common cusp kernel on a genuine
subthreshold original eigengraph. -/
theorem allCuspidal_iff_cuspMeanCoefficient_zero {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) :
    IsAllCuspidal hN F ↔ ∀ g, cuspMeanCoefficient hN F g = 0 := by
  refine ⟨fun hc g => hc g 1 zero_lt_one, fun hc g y hy => ?_⟩
  rw [cuspMean_eq_power hN F g hr hF hy, hc g, zero_mul]

/-- The exact constant-term power for the canonical representative of an arbitrary original
small surface eigenvector, with no cusp condition on that eigenvector. -/
theorem smallEigenvector_cuspMean_eq_power {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (h0 : 0 ≤ lam) (hlt : lam < 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val)
    (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (modularCuspChart hN
      (TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative hN u lam h0 hlt.le heig) g) 0 y =
      cuspMeanCoefficient hN
        (TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative hN u lam h0 hlt.le heig) g *
      ZeroMode.power (1 / 2 - TauCetiPort.Smooth.complementaryOrder lam) y := by
  apply cuspMean_eq_power hN _ g (r := TauCetiPort.Smooth.complementaryOrder lam)
    (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) _ hy
  intro z
  rw [TauCetiPort.Smooth.complementaryOrder_eigenvalue hlt.le]
  exact TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_laplacian
    hN u lam h0 hlt.le heig z

/-- On the exact Euler coefficients, every native good-prime Hecke map is an explicit finite
sum over the actual integral cusp factors. -/
theorem smoothHecke_cuspMeanCoefficient {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) (g : SL(2, ℤ)) :
    cuspMeanCoefficient hN (Hecke.smoothHeckeCorrespondence hN hp.pos F) g =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ i : Option (Fin p),
        cuspMeanCoefficient hN F (primeCuspTarget hp.pos g i) *
          ZeroMode.power (1 / 2 - r) ((primeCuspUpper hp.pos g i).affineScale : ℝ) := by
  rw [cuspMeanCoefficient, smoothHecke_cusp_mean hN hp hpN F g zero_lt_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ha : (0 : ℝ) < (primeCuspUpper hp.pos g i).affineScale := by
    exact_mod_cast (primeCuspUpper hp.pos g i).affineScale_pos
  simpa only [mul_one] using cuspMean_eq_power hN F (primeCuspTarget hp.pos g i) hr hF
    (mul_pos ha zero_lt_one)

end

end Erdos287.SpectralGap.Residual
