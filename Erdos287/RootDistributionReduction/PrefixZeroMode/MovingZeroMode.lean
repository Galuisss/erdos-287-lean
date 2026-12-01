import Erdos287.RootDistributionReduction.PrefixZeroMode.MovingCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

theorem unitCompletedRootPair_singleton_zero_kernel (q₁ q₂ c₁ c₂ m n : ℕ)
    [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂) :
    unitCompletedRootPair q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) 0 =
      (if m.Coprime q₁ then (1 : ℂ) else 0) * (if n.Coprime q₂ then (1 : ℂ) else 0) *
        ratioKernel (Nat.gcd q₁ q₂) (rootRatioClass (Nat.gcd q₁ q₂) c₁ c₂
          (hc₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)) (hc₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂))) m n := by
  rw [unitCompletedRootPair_zero_ratioError q₁ q₂ c₁ c₂ hc₁ hc₂, ratioError_eq_kernel]
  simp only [sum_singleton, coprimeCoefficient, star_one]

def movingUnitRatioError (r : ℕ) (w₁ L₁ R₁ w₂ L₂ R₂ u : ℝ)
    (q₁ q₂ c₁ c₂ : ℕ) (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ :=
  ratioError V₁ V₂
    (coprimeCoefficient q₁ (smoothProductWindowCoefficient r w₁ L₁ R₁ u β₁))
    (coprimeCoefficient q₂ (fun n ↦ star (smoothProductWindowCoefficient r w₂ L₂ R₂ u β₂ n)))
    (Nat.gcd q₁ q₂) (rootRatioClass (Nat.gcd q₁ q₂) c₁ c₂
      (hc₁.of_dvd_right (Nat.gcd_dvd_left q₁ q₂)) (hc₂.of_dvd_right (Nat.gcd_dvd_right q₁ q₂)))

/-- The original product windows stay inside the actual physical zero mode. -/
theorem productWindowUnitPairFrequency_zero (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    productWindowUnitPairFrequency rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0 =
      (Nat.lcm q₁ q₂ : ℂ)⁻¹ * ∫ u : ℝ, (DICutoff.phi rPhi (u / M) : ℂ) *
        movingUnitRatioError r w₁ L₁ R₁ w₂ L₂ R₂ u q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ := by
  let F : ℕ → ℕ → ℝ → ℂ := fun m n u ↦
    (β₁ m * star (β₂ n) * (Nat.lcm q₁ q₂ : ℂ)⁻¹ *
      unitCompletedRootPair q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) 0) *
      pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n u
  have hi (m n : ℕ) : Integrable (F m n) :=
    (pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n).integrable.const_mul _
  calc
    _ = ∑ m ∈ V₁, ∑ n ∈ V₂, ∫ u : ℝ, F m n u := by
      unfold productWindowUnitPairFrequency
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      rw [unitDoubleSchwartzFrequency, Int.cast_zero, zero_div, Poisson.fourier_zero]
      dsimp only [F]
      rw [integral_const_mul]
      ring
    _ = ∫ u : ℝ, ∑ m ∈ V₁, ∑ n ∈ V₂, F m n u := by
      rw [integral_finsetSum V₁ (fun m hm ↦ integrable_finsetSum V₂ (fun n hn ↦ hi m n))]
      apply sum_congr rfl
      intro m hm
      rw [integral_finsetSum V₂ (fun n hn ↦ hi m n)]
    _ = ∫ u : ℝ, (Nat.lcm q₁ q₂ : ℂ)⁻¹ * ((DICutoff.phi rPhi (u / M) : ℂ) *
        movingUnitRatioError r w₁ L₁ R₁ w₂ L₂ R₂ u q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u ↦ by
        dsimp only
        unfold movingUnitRatioError
        rw [ratioError_eq_kernel]
        simp only [mul_sum]
        apply sum_congr rfl
        intro m hm
        apply sum_congr rfl
        intro n hn
        dsimp only [F]
        rw [unitCompletedRootPair_singleton_zero_kernel q₁ q₂ c₁ c₂ m n hc₁ hc₂,
          pairProductSchwartz_apply]
        by_cases hm' : m.Coprime q₁ <;> by_cases hn' : n.Coprime q₂ <;>
          simp [coprimeCoefficient, smoothProductWindowCoefficient, hm', hn', star_mul,
            Complex.star_def, Complex.conj_ofReal] <;> ring
    _ = _ := integral_const_mul _ _

theorem productWindowUnitPairFrequency_zero_normalized (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    productWindowUnitPairFrequency rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ 0 =
      (M / (Nat.lcm q₁ q₂ : ℝ) : ℂ) * ∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) *
        movingUnitRatioError r w₁ L₁ R₁ w₂ L₂ R₂ (M * x) q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ := by
  rw [productWindowUnitPairFrequency_zero rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂]
  let G : ℝ → ℂ := fun u ↦ (DICutoff.phi rPhi (u / M) : ℂ) *
    movingUnitRatioError r w₁ L₁ R₁ w₂ L₂ R₂ u q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂
  have hc : (∫ u : ℝ, G u) = (M : ℂ) * ∫ x : ℝ, G (M * x) := by
    rw [Measure.integral_comp_mul_left]
    simp only [abs_of_pos (inv_pos.mpr hM), Complex.real_smul, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ (show (M : ℂ) ≠ 0 by exact_mod_cast hM.ne'), one_mul]
  have hG : (∫ u : ℝ, G u) = (M : ℂ) * ∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) *
      movingUnitRatioError r w₁ L₁ R₁ w₂ L₂ R₂ (M * x) q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂ := by
    simpa only [G, mul_div_cancel_left₀ _ hM.ne'] using hc
  rw [hG]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
  ring

end

end Erdos287.PairPrimeMoment
