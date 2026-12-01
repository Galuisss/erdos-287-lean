import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.WFColumn

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set Finset MeasureTheory
open scoped SchwartzMap FourierTransform

 theorem typeIFirstFourier_finite_mellin_inverse {ι : Type*} (T : Finset ι)
    (order : ℕ) (τ a S : ℝ) (X R : ι → ℝ) (c : ι → ℂ)
    (hX : ∀ p ∈ T, X p ∈ Icc (1 : ℝ) 2) (hR : ∀ p ∈ T, R p ∈ Icc (1 : ℝ) 2)
    (hS : S ∈ Icc (1 : ℝ) 2) :
    (∑ p ∈ T, c p * 𝓕 (twistedSchwartzPhi order τ) (a * X p / (R p * S))) =
      ∫ ξ : ℝ, geometricMellinPhase (-ξ) S *
        (∑ p ∈ T, c p * geometricMellinPhase ξ (X p) * geometricMellinPhase (-ξ) (R p)) *
        typeIFirstMellinDensity order τ a ξ := by
  have hI (p : ι) : Integrable (fun ξ : ℝ ↦ c p * (geometricMellinPhase ξ (X p) *
      geometricMellinPhase (-ξ) (R p) * geometricMellinPhase (-ξ) S *
      typeIFirstMellinDensity order τ a ξ)) :=
    (typeIFirstMellinDensity_phase_integrable order τ a (X p) (R p) S).const_mul _
  calc
    _ = ∑ p ∈ T, ∫ ξ : ℝ, c p * (geometricMellinPhase ξ (X p) *
        geometricMellinPhase (-ξ) (R p) * geometricMellinPhase (-ξ) S *
        typeIFirstMellinDensity order τ a ξ) := by
      apply sum_congr rfl
      intro p hp
      rw [typeIFirstFourier_mellin_inverse order τ a (hX p hp) (hR p hp) hS, integral_const_mul]
    _ = ∫ ξ : ℝ, ∑ p ∈ T, c p * (geometricMellinPhase ξ (X p) *
        geometricMellinPhase (-ξ) (R p) * geometricMellinPhase (-ξ) S *
        typeIFirstMellinDensity order τ a ξ) := (integral_finset_sum T (fun p _ ↦ hI p)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only
        rw [mul_sum, sum_mul]
        apply sum_congr rfl
        intro p hp
        ring

 theorem typeIFirstFourier_scaled_mellin_inverse (order : ℕ) (τ ε M : ℝ) (F d : ℕ)
    {R H C : ℝ} (hR : 0 < R) (hH : 0 < H) (hC : 0 < C) (hF : 0 < F) (hd : 0 < d)
    {r h c : ℕ} (hr : (r : ℝ) / R ∈ Icc (1 : ℝ) 2)
    (hh : (h : ℝ) / H ∈ Icc (1 : ℝ) 2) (hc : (c : ℝ) / C ∈ Icc (1 : ℝ) 2) :
    𝓕 (twistedSchwartzPhi order τ) (ε * M * h / ((F : ℝ) * d ^ 2 * r * c)) =
      ∫ ξ : ℝ, geometricMellinPhase ξ ((h : ℝ) / H) *
        geometricMellinPhase (-ξ) ((r : ℝ) / R) * geometricMellinPhase (-ξ) ((c : ℝ) / C) *
        typeIFirstMellinDensity order τ (ε * M * H / ((F : ℝ) * d ^ 2 * R * C)) ξ := by
  have hr0 : (r : ℝ) ≠ 0 := ne_of_gt (by nlinarith [(le_div_iff₀ hR).mp hr.1])
  have hc0 : (c : ℝ) ≠ 0 := ne_of_gt (by nlinarith [(le_div_iff₀ hC).mp hc.1])
  have hF0 : (F : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : ε * M * h / ((F : ℝ) * d ^ 2 * r * c) =
      (ε * M * H / ((F : ℝ) * d ^ 2 * R * C)) * ((h : ℝ) / H) /
        (((r : ℝ) / R) * ((c : ℝ) / C)) := by
    field_simp [hR.ne', hH.ne', hC.ne', hF0, hd0, hr0, hc0]
  rw [he]
  exact typeIFirstFourier_mellin_inverse order τ _ hh hr hc

end

end Erdos287.PairPrimeMoment
