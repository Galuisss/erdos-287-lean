import Erdos287.RatioAverage.ConductorReduction

/-! Actual maximal ratio averages and their exact low/high conductor split. -/

namespace Erdos287.RatioAverage

open scoped Classical
open _root_.BombieriVinogradov.VaughanMeanValue

/-- The actual class maximum at one modulus. -/
noncomputable def maximalRatioError (a b : ℕ → ℂ) (M q : ℕ) : ℝ :=
  ⨆ ρ : (ZMod q)ˣ, ‖ratioError (Finset.Icc 1 M) (Finset.Icc 1 M) a b q ρ‖

/-- The actual ratio average through the ambient modulus cutoff. -/
noncomputable def ratioMean (a b : ℕ → ℂ) (M H : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 H, maximalRatioError a b M q

noncomputable def lowConductorRatioMean (a b : ℕ → ℂ) (M R H : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 H, ∑ r ∈ q.divisors,
    if r ≤ R then
      nonprincipalPrimitiveProductNorm
        (fun n => if Nat.Coprime n (q / r) then a n else 0)
        (fun n => if Nat.Coprime n (q / r) then b n else 0) M r / q.totient
    else 0

theorem ratioMean_le_conductor_split (a b : ℕ → ℂ) (M R H : ℕ) :
    ratioMean a b M H ≤ lowConductorRatioMean a b M R H + highConductorRatioMean a b M R H := by
  classical
  unfold ratioMean lowConductorRatioMean highConductorRatioMean
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
  unfold maximalRatioError
  apply ciSup_le
  intro ρ
  apply (norm_ratioError_le_nonprincipal _ _ a b q ρ).trans
  rw [nonprincipal_bilinear_conductor_reduction, Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _hr
  by_cases hcut : r ≤ R
  · simp only [ite_eq_left hcut, ite_eq_right (not_lt.mpr hcut), add_zero]
    exact le_rfl
  · simp only [ite_eq_right hcut, ite_eq_left (lt_of_not_ge hcut), zero_add]
    exact le_rfl

/-- B2's high-conductor estimate attached to the actual finite ratio discrepancy. -/
theorem ratioMean_le_low_add_large_sieve (a b : ℕ → ℂ) (M R H : ℕ)
    (hR : 1 ≤ R) (hRH : R ≤ H) :
    ratioMean a b M H ≤ lowConductorRatioMean a b M R H +
      (1 + Real.log H) ^ 2 *
        ((36 * Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
          (2 * (M : ℝ) / R + 2 * H)) :=
  (ratioMean_le_conductor_split a b M R H).trans
    (add_le_add (le_refl _) (highConductorRatioMean_le a b M R H hR hRH))

end Erdos287.RatioAverage
