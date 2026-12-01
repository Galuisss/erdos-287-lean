import Erdos287.SpectralGap.FullCoefficients

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare PoincareBound SpectralProbe
open scoped ComplexConjugate

noncomputable section

/-- The fixed probe has at most linear square-norm growth in its Fourier frequency. -/
theorem singleVector_norm_sq_le {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0) :
    ‖singleVector hN n hn‖ ^ 2 ≤
      (1 + 100 * Real.pi * (n.natAbs : ℝ) / N) * (5 / 3) := by
  classical
  let g := scaledProbe (1 / 100)
  have hnpos : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  let hφ := sqrtProfile_continuous (scaledProbe_continuous (1 / 100)) (n.natAbs : ℝ)
  let hb := div_pos (by norm_num : (0 : ℝ) < 1 / 100) hnpos
  let hcut : ∀ y, sqrtProfile g (n.natAbs : ℝ) y ≠ 0 →
      (1 / 100) / (n.natAbs : ℝ) ≤ y ∧ y ≤ (2 * (1 / 100)) / (n.natAbs : ℝ) :=
    fun y hy => sqrtProfile_heightSupport hnpos
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy
  have h := combinationL2_synthesis_bound hN {n} (fun _ => 1)
    (fun _ => sqrtProfile g (n.natAbs : ℝ)) (fun _ _ => hφ) hb (fun _ _ => hcut)
  have he : combinationL2 hN {n} (fun _ => 1)
      (fun _ => sqrtProfile g (n.natAbs : ℝ)) (fun _ _ => hφ) hb (fun _ _ => hcut) =
      singleVector hN n hn := by
    unfold combinationL2 singleVector
    apply (MemLp.toLp_eq_toLp_iff _ _).mpr
    filter_upwards [] with q
    simp only [surfaceCombination, Finset.sum_singleton, one_mul]
    rfl
  rw [he] at h
  simp only [Finset.sum_singleton, norm_one, one_pow, one_mul] at h
  have hm := sqrtProfile_mass g hnpos
  rw [hm] at h
  have hconst : 1 + Real.pi / ((N : ℝ) * ((1 / 100) / (n.natAbs : ℝ))) =
      1 + 100 * Real.pi * (n.natAbs : ℝ) / N := by
    field_simp
  rw [hconst] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left (scaledProbe_logMass_le (by norm_num))
  positivity

/-- A fixed linear growth constant for the actual single-mode Poincaré probes. -/
def singleVectorGrowth (N : ℕ) : ℝ := 1 + (5 / 3) * (1 + 100 * Real.pi / N)

lemma singleVectorGrowth_pos (N : ℕ) : 0 < singleVectorGrowth N := by
  unfold singleVectorGrowth
  positivity

theorem singleVector_norm_le {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0) :
    ‖singleVector hN n hn‖ ≤ singleVectorGrowth N * (1 + (n.natAbs : ℝ)) := by
  have h := singleVector_norm_sq_le hN hn
  have hm : (0 : ℝ) ≤ n.natAbs := Nat.cast_nonneg _
  have hn0 := norm_nonneg (singleVector hN n hn)
  have hsq := sq_nonneg (‖singleVector hN n hn‖ - 1)
  have hmul : 100 * Real.pi * (n.natAbs : ℝ) / N =
      (100 * Real.pi / N) * (n.natAbs : ℝ) := by ring
  rw [hmul] at h
  have hc : 0 ≤ 100 * Real.pi / N := by positivity
  unfold singleVectorGrowth
  nlinarith

/-- The actual exceptional coefficients have polynomial growth at every real order. -/
theorem exceptionalCoefficient_norm_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (r : ℝ) (n : ℤ) :
    ‖exceptionalCoefficient hN u r n‖ ≤
      (‖u‖ * singleVectorGrowth N / besselAverage r (1 / 100)) *
        (1 + (n.natAbs : ℝ)) := by
  have hB := SpectralGap.besselAverage_pos_all r (by norm_num : (0 : ℝ) < 1 / 100)
  by_cases hn : n = 0
  · subst n
    simpa [exceptionalCoefficient] using
      div_nonneg (mul_nonneg (norm_nonneg u) (singleVectorGrowth_pos N).le) hB.le
  · rw [exceptionalCoefficient, dite_eq_right hn, norm_div, Complex.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    apply (div_le_div_of_nonneg_right (norm_inner_le_norm _ _) hB.le).trans
    have hh := mul_le_mul_of_nonneg_left (singleVector_norm_le hN hn) (norm_nonneg u)
    convert div_le_div_of_nonneg_right hh hB.le using 1 <;> ring

end

end Erdos287.TauCetiPort.Smooth
