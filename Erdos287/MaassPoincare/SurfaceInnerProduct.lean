module

public import Erdos287.MaassPoincare.SurfaceL2

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

lemma surface_pairing_unfold {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    (∫ u : CongruenceSurface N, seriesOnSurface N n φ u * conj (seriesOnSurface N m ψ u)
      ∂quotientArea N) =
      ∫ z in standardStrip, seed n φ z * conj (series N m ψ z) := by
  have hP := measurable_seriesOnSurface hN n hφ hb (fun y hy => (hφcut y hy).1)
  have hQ := measurable_seriesOnSurface hN m hψ hc (fun y hy => (hψcut y hy).1)
  have hm : Measurable (fun u : CongruenceSurface N =>
      seriesOnSurface N n φ u * conj (seriesOnSurface N m ψ u)) :=
    hP.mul (Complex.continuous_conj.measurable.comp hQ)
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  calc
    (∫ u : CongruenceSurface N, seriesOnSurface N n φ u * conj (seriesOnSurface N m ψ u)
        ∂quotientArea N) =
        ∫ z in congruenceDomain N, series N n φ z * conj (series N m ψ z) := by
      rw [quotientArea, integral_map hπ.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = ∫ z in standardStrip, seed n φ z * conj (series N m ψ z) := by
      have hcont : Continuous (fun z => conj (series N m ψ z)) :=
        Complex.continuous_conj.comp (series_continuous hN m hψ hc (fun y hy => (hψcut y hy).1))
      have hinv : ∀ (g : CongruenceSubgroup.Gamma0 N) z,
          conj (series N m ψ (g.val • z)) = conj (series N m ψ z) :=
        fun g z => congrArg conj (series_invariant m ψ g z)
      exact (integrable_and_unfold_series_mul hN n hφ hb hφcut hcont hinv).2

/-- The actual Hilbert-space inner product on the true congruence quotient unfolds to the standard
cusp strip with its original Fourier seed and invariant hyperbolic area. -/
lemma poincareL2_inner_unfold {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (poincareL2 hN m hψ hc hψcut) (poincareL2 hN n hφ hb hφcut) =
      ∫ z in standardStrip, seed n φ z * conj (series N m ψ z) := by
  rw [L2.inner_def]
  apply Eq.trans _ (surface_pairing_unfold hN n m hφ hψ hb hc hφcut hψcut)
  apply integral_congr_ae
  have hP := (memLp_seriesOnSurface hN n hφ hb hφcut).coeFn_toLp
  have hQ := (memLp_seriesOnSurface hN m hψ hc hψcut).coeFn_toLp
  filter_upwards [hP, hQ] with u hu hv
  change inner ℂ ((poincareL2 hN m hψ hc hψcut) u) ((poincareL2 hN n hφ hb hφcut) u) = _
  change (poincareL2 hN n hφ hb hφcut) u = seriesOnSurface N n φ u at hu
  change (poincareL2 hN m hψ hc hψcut) u = seriesOnSurface N m ψ u at hv
  rw [RCLike.inner_apply, hu, hv]

end Erdos287.MaassPoincare
