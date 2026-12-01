import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GlobalFiniteCauchy
import Erdos287.RootDistributionReduction.TypeIISharedShort.IntegralEnergy.Bound
import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.Normalized

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set
open scoped Classical SchwartzMap FourierTransform

theorem sharedShort_profile_global_cauchy {ι κ ν : Type*}
    (Ps : Finset ι) (Ms : Finset κ) (Ts : Finset ν)
    (g₁ g₂ : 𝓢(ℝ, ℂ)) {M T Cmin Cmax U C B : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (hCmax : 0 < Cmax)
    (hratio : Cmax ≤ 16 * Cmin) (hU : 0 ≤ U) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (a F : ι → κ → ν → (ℝ × ℝ) × (ℝ × ℝ) → ℂ)
    (E : ι → κ → ν → (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (ha : ∀ q, ∀ p ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖a p m t q‖ ≤ 1)
    (hF : ∀ q, ∀ p ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖F p m t q‖ ^ 2 ≤ C * E p m t q)
    (hE : ∀ q, (∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, E p m t q) ≤ B) :
    ‖∫ q : (ℝ × ℝ) × (ℝ × ℝ),
      (typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax q.1 q.2.2 : ℂ) *
        ∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, a p m t q * F p m t q
      ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume))‖ ^ 2 ≤
      (U * typeIISharedMellinMass g₁ g₂) ^ 2 * (Ps.card : ℝ) * Ms.card * Ts.card * C * B := by
  let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)
  let W (q : (ℝ × ℝ) × (ℝ × ℝ)) := typeIISharedProfileWeight g₁ g₂ M T Cmin Cmax q.1 q.2.2
  let G (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ := (W q : ℂ) *
    ∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, a p m t q * F p m t q
  let cost := (Ps.card : ℝ) * Ms.card * Ts.card * C
  have hcost : 0 ≤ cost := by positivity
  have hpoint (q) : ‖G q‖ ^ 2 ≤ W q ^ 2 * (cost * B) := by
    have he := (sharedShort_triple_finite_cauchy Ps Ms Ts
      (fun p m t ↦ a p m t q) (fun p m t ↦ F p m t q) (fun p m t ↦ E p m t q) hC (ha q) (hF q)).trans
      (mul_le_mul_of_nonneg_left (hE q) hcost)
    have hW : 0 ≤ W q := typeIISharedProfileWeight_nonneg g₁ g₂ hM hT hCmin q.1 q.2.2
    simpa only [G, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      mul_le_mul_of_nonneg_left he (sq_nonneg (W q))
  have he := typeIIShared_integral_norm_sq_le μ W
    (fun q ↦ typeIISharedProfileWeight_nonneg g₁ g₂ hM hT hCmin q.1 q.2.2)
    (typeIISharedProfileWeight_integrable g₁ g₂ hM hT hCmax U) G (mul_nonneg hcost hB) hpoint
  have hmass := typeIISharedProfileWeight_mass g₁ g₂ hM hT hCmin hCmax hratio hU
  have hmass0 : 0 ≤ ∫ q, W q ∂μ := integral_nonneg
    (fun q ↦ typeIISharedProfileWeight_nonneg g₁ g₂ hM hT hCmin q.1 q.2.2)
  apply he.trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmass0 hmass 2) (mul_nonneg hcost hB)).trans_eq
  dsimp only [cost]
  ring

end
end Erdos287.PairPrimeMoment
