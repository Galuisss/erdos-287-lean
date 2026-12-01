import Erdos287.HolomorphicPoincare.GaussianMajorant
import Erdos287.HolomorphicPoincare.WeightTwoCuspForm
import Erdos287.HolomorphicPoincare.GaussianConvergence

/-! Uniform domination and actual Petersson convergence of the Gaussian regularizations. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve Set Filter
open scoped MatrixGroups ModularForm Topology ComplexConjugate

lemma gaussianPairingMajorant_tendsto_cells {N : ℕ} [NeZero N] (n : ℕ) (f : Forms N 2)
    (a : SL(2, ℤ)) : Tendsto (fun z => gaussianPairingMajorant n f (a • z))
      (atImInfty ⊓ 𝓟 (verticalStrip 1 1)) (𝓝 0) := by
  let C : ℝ := 1 + Real.pi * completionMass N n +
    4 * Real.pi ^ 2 * n * completionMass N n * cuspDenominatorConstant a 1 ^ 4 +
    6 * Real.pi * completionMass N n * cuspDenominatorConstant a 1 ^ 2
  have ht := (native_slash_polynomial_decay f a (3 : ℕ)).const_mul C
  simp only [Real.rpow_natCast, mul_zero, Nat.cast_ofNat] at ht
  have hr (z : UpperHalfPlane) : z.im ^ (3 : ℝ) = z.im ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast z.im 3
  simp_rw [hr] at ht
  apply squeeze_zero' (Filter.Eventually.of_forall (fun z => gaussianPairingMajorant_nonneg n f (a • z))) _
    (ht.mono_left inf_le_left)
  apply Filter.mem_inf_of_right
  rw [Filter.mem_principal]
  intro z hz
  simpa only [Set.mem_setOf_eq, Function.comp_apply, C] using
    gaussianPairingMajorant_slash_bound n f a z hz.1 hz.2

theorem gaussianPairingMajorant_bounded {N : ℕ} [NeZero N] (n : ℕ) (f : Forms N 2) :
    ∃ C : ℝ, ∀ z ∈ congruenceDomain N, gaussianPairingMajorant n f z ≤ C :=
  exists_bound_congruenceDomain_of_tendsto_cells (gaussianPairingMajorant_continuous n f)
    (gaussianPairingMajorant_tendsto_cells n f)

/-- The actual Gaussian Petersson integrals converge to the native weight-two cusp-form pairing. -/
theorem integral_petersson_gaussianSeries_tendsto {N n : ℕ} [NeZero N] (hn : 0 < n)
    (f : Forms N 2) :
    Tendsto (fun ε : ℝ => ∫ z in congruenceDomain N,
      petersson 2 (gaussianSeries N n ε) f z) (𝓝[>] 0)
      (𝓝 (∫ z in congruenceDomain N, petersson 2 (weightTwoCuspForm (N := N) hn) f z)) := by
  letI : IsFiniteMeasure (volume.restrict (congruenceDomain N)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_congruenceDomain_lt_top N⟩
  obtain ⟨C, hC⟩ := gaussianPairingMajorant_bounded n f
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => max C 0)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (petersson_continuous 2 (gaussianSeries_continuous n hε)
      (ModularFormClass.continuous f)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem (isOpen_congruenceDomain N).measurableSet] with z hz
    have he : gaussianSeries N n ε = groupedGaussianSeries N n ε :=
      funext (gaussianSeries_eq_grouped n hε)
    rw [he]
    exact (norm_petersson_groupedGaussianSeries_le hn hε.le f z).trans
      ((hC z hz).trans (le_max_left C 0))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun z => by
      have hh := (((Complex.continuous_conj.tendsto (weightTwoFunction N n z)).comp
        (gaussianSeries_tendsto_endpoint (N := N) hn z)).mul_const (f z)).mul_const
        ((z.im : ℂ) ^ (2 : ℤ))
      simpa only [petersson, weightTwoCuspForm_apply, Function.comp_apply] using hh)

end

end Erdos287.HolomorphicPoincare
