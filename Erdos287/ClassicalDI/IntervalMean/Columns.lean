import Erdos287.ClassicalDI.IntervalMean.Mass
import Erdos287.ClassicalDI.IntervalMean.Abel
import Erdos287.SpectralProbe.CoefficientFilters
import Mathlib.Analysis.Normed.Lp.PiLp

/-! The complete level window as one actual Hilbert column. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option backward.isDefEq.respectTransparency false

def growthColumn {N : ℕ} (hN : 0 < N) (Y : ℝ) (hY : 0 < Y) (n : ℤ) :
    Lp ℂ 2 (quotientArea N) :=
  cfcHom (bandLaplacian_isSelfAdjoint hN (1 / 4))
    (exceptionalHalfGrowthProfile (bandLaplacian hN (1 / 4)) Y hY)
    (surfaceSpectralProjection hN exceptionalBand measurableSet_exceptionalBand
      (bandCoefficientAt hN (1 / 4) n))

theorem growthVector_eq_sum {N : ℕ} (hN : 0 < N) (Y : ℝ) (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    growthVector hN Y hY I a hn0 = ∑ n ∈ I, star (a n) • growthColumn hN Y hY n := by
  unfold growthVector coefficientVector subbandCoefficientVector
  rw [bandCoefficientVector_eq_sum]
  simp only [map_sum, map_smul, growthColumn, starRingEnd_apply]

abbrev WindowSpace (L : ℝ) :=
  PiLp 2 (fun N : levelWindow L => Lp ℂ 2 (quotientArea N.val))

def windowColumn (L Y : ℝ) (hY : 0 < Y) (n : ℤ) : WindowSpace L :=
  WithLp.toLp 2 (fun N => growthColumn (levelWindow_pos N.property) Y hY n)

def windowSum (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ) : WindowSpace L :=
  ∑ n ∈ I, star (a n) • windowColumn L Y hY n

theorem windowSum_apply (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) (a : ℤ → ℂ)
    (N : levelWindow L) :
    windowSum L Y hY I a N =
      ∑ n ∈ I, star (a n) • growthColumn (levelWindow_pos N.property) Y hY n := by
  classical
  unfold windowSum
  change (PiLp.projₗ 2 (𝕜 := ℂ)
    (fun N : levelWindow L => Lp ℂ 2 (quotientArea N.val)) N)
    (∑ n ∈ I, star (a n) • windowColumn L Y hY n) = _
  rw [map_sum]
  simp only [map_smul, PiLp.projₗ_apply, windowColumn, PiLp.toLp_apply]

theorem windowSum_norm_sq (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ‖windowSum L Y hY I a‖ ^ 2 = mean L Y I a hn0 := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold mean
  apply Finset.sum_congr rfl
  intro N hN
  rw [windowSum_apply, ← growthVector_eq_sum, growthVector_norm_sq]

theorem windowSum_one (L Y : ℝ) (hY : 0 < Y) (I : Finset ℤ) :
    windowSum L Y hY I (fun _ => 1) = ∑ n ∈ I, windowColumn L Y hY n := by
  simp only [windowSum, star_one, one_smul]

end
end Erdos287.ClassicalDI.IntervalMean
