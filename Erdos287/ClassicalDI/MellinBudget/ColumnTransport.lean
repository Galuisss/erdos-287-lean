import Erdos287.ClassicalDI.IntervalMean.Columns
import Erdos287.SpectralProbe.Conjugation.Coefficients
import Erdos287.SpectralProbe.MellinTwist
import Erdos287.RootDistributionReduction.PoissonRatioMellin

namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe PairPrimeMoment
open MaassPoincare.Conjugation
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

theorem surfaceMass_negate {N : ℕ} (hN : 0 < N) (Y : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    IntervalMean.surfaceMass hN Y I a hn0 =
      IntervalMean.surfaceMass hN Y (I.image (fun n => -n))
        (fun n => star (a (-n))) (SpectralProbe.Conjugation.negate_nonzero I hn0) := by
  unfold IntervalMean.surfaceMass
  simp only [star_star]
  have hv := SpectralProbe.Conjugation.bandCoefficientVector_conjugate hN (1 / 4)
    I (fun n => star (a n)) hn0
  simp only [starRingEnd_apply, star_star] at hv
  rw [hv, surfaceSpectralMeasure_conjugate]

theorem mean_negate (L Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    IntervalMean.mean L Y I a hn0 =
      IntervalMean.mean L Y (I.image (fun n => -n)) (fun n => star (a (-n)))
        (SpectralProbe.Conjugation.negate_nonzero I hn0) := by
  unfold IntervalMean.mean
  exact Finset.sum_congr rfl (fun N _ => surfaceMass_negate _ Y I a hn0)

theorem surfaceMass_congr {N : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 0 < Y)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hab : ∀ n ∈ I, a n = b n) :
    IntervalMean.surfaceMass hN Y I a hn0 = IntervalMean.surfaceMass hN Y I b hn0 := by
  have hvec : IntervalMean.growthVector hN Y hY I a hn0 =
      IntervalMean.growthVector hN Y hY I b hn0 := by
    simp_rw [IntervalMean.growthVector_eq_sum]
    exact Finset.sum_congr rfl (fun n hn => by rw [hab n hn])
  rw [← IntervalMean.growthVector_norm_sq hN Y hY I a hn0,
    ← IntervalMean.growthVector_norm_sq hN Y hY I b hn0, hvec]

theorem mean_congr (L : ℝ) {Y : ℝ} (hY : 0 < Y)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hab : ∀ n ∈ I, a n = b n) :
    IntervalMean.mean L Y I a hn0 = IntervalMean.mean L Y I b hn0 := by
  unfold IntervalMean.mean
  exact Finset.sum_congr rfl (fun N _ => surfaceMass_congr _ hY I a b hn0 hab)

theorem surfaceMass_unit_mul {N : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (α : ℂ) (hα : ‖α‖ = 1) :
    IntervalMean.surfaceMass hN Y I (fun n => α * a n) hn0 =
      IntervalMean.surfaceMass hN Y I a hn0 := by
  have hvec : IntervalMean.growthVector hN Y hY I (fun n => α * a n) hn0 =
      star α • IntervalMean.growthVector hN Y hY I a hn0 := by
    simp_rw [IntervalMean.growthVector_eq_sum]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [star_mul, mul_smul]
    exact smul_comm _ _ _
  rw [← IntervalMean.growthVector_norm_sq hN Y hY I (fun n => α * a n) hn0,
    hvec, norm_smul, norm_star, hα, one_mul,
    IntervalMean.growthVector_norm_sq hN Y hY I a hn0]

theorem mean_unit_mul (L : ℝ) {Y : ℝ} (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (α : ℂ) (hα : ‖α‖ = 1) :
    IntervalMean.mean L Y I (fun n => α * a n) hn0 = IntervalMean.mean L Y I a hn0 := by
  unfold IntervalMean.mean
  exact Finset.sum_congr rfl (fun N _ => surfaceMass_unit_mul _ hY I a hn0 α hα)

theorem phase_as_twist {P : ℝ} (hP : 0 < P) (ξ : ℝ) {n : ℤ} (hn : n ≠ 0) :
    geometricMellinPhase ξ ((n.natAbs : ℝ) / P) =
      geometricMellinPhase (-ξ) P * spectralTwist (fun _ => 1) (2 * Real.pi * ξ) n := by
  have hnpos : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  simp only [geometricMellinPhase, spectralTwist, one_mul, ← Complex.exp_add]
  congr 1
  rw [Real.log_div hnpos.ne' hP.ne']
  push_cast
  ring

theorem mean_phase_eq_twist (L : ℝ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (I : Finset ℤ) (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℝ) :
    IntervalMean.mean L Y I (fun n => geometricMellinPhase ξ ((n.natAbs : ℝ) / P)) hn0 =
      IntervalMean.mean L Y I (spectralTwist (fun _ => 1) (2 * Real.pi * ξ)) hn0 := by
  apply (mean_congr L hY I _ _ hn0
    (fun n hn => phase_as_twist hP ξ (hn0 n hn))).trans
  exact mean_unit_mul L hY I _ hn0 (geometricMellinPhase (-ξ) P)
    (geometricMellinPhase_norm _ _)

end

end Erdos287.ClassicalDI.MellinBudget
