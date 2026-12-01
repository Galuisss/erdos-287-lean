module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Interchange of two genuine limits from a uniform squared-norm band tail. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

open Filter
open scoped Topology

theorem tendsto_of_uniform_band_sq_tail (F : ℕ → ℝ → ℂ) (f : ℕ → ℂ) (G : ℝ → ℂ)
    (L : ℂ) (R : ℕ → ℝ) (J₀ : ℕ)
    (hf : ∀ j, Tendsto (F j) atTop (𝓝 (f j)))
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j => F j D) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) (hR : Tendsto R atTop (𝓝 0))
    (htail : ∀ j, J₀ ≤ j → ∀ k, j ≤ k → ∀ D, 1 ≤ D → ‖F k D - F j D‖ ^ 2 ≤ R j) :
    Tendsto f atTop (𝓝 L) := by
  have hclose (j : ℕ) (hj : J₀ ≤ j) (D : ℝ) (hD : 1 ≤ D) : ‖G D - F j D‖ ^ 2 ≤ R j := by
    apply le_of_tendsto (((hG D hD).sub_const (F j D)).norm.pow 2)
    filter_upwards [eventually_ge_atTop j] with k hk
    exact htail j hj k hk D hD
  have hclose' : ∀ᶠ j : ℕ in atTop, ‖f j - L‖ ^ 2 ≤ R j := by
    filter_upwards [eventually_ge_atTop J₀] with j hj
    have hh : ‖L - f j‖ ^ 2 ≤ R j := by
      apply le_of_tendsto (((hL.sub (hf j)).norm).pow 2)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
      exact hclose j hj D hD
    simpa only [norm_sub_rev] using hh
  have hs : Tendsto (fun j => ‖f j - L‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) hclose' hR
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  change Tendsto (fun j => Real.sqrt (‖f j - L‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hh
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

end Erdos287.KuznetsovRadial
