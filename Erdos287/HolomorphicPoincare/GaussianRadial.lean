module

public import Erdos287.HolomorphicPoincare.GaussianSeed
public import Erdos287.HolomorphicPoincare.Pairing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact horizontal coefficient pairing and the actual endpoint radial Gamma limit. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve Filter
open scoped ComplexConjugate MatrixGroups Topology

lemma horizontal_petersson_gaussianSeed_pairing {N : ℕ} [NeZero N] (n : ℕ)
    (ε : ℝ) (f : Forms N 2) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, (1 / y ^ 2 : ℝ) •
      petersson 2 (gaussianSeed n ε) f (ofComplex (⟨x, y⟩ : ℂ))) =
      ((Real.exp (-ε / y) * Real.exp (-(4 * Real.pi * n * y)) : ℝ) : ℂ) *
        qCoefficient f n := by
  have him (x : ℝ) : (ofComplex (⟨x, y⟩ : ℂ)).im = y := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  simp_rw [petersson_gaussianSeed, him, ← mul_smul_comm]
  rw [integral_const_mul]
  have hh := horizontal_petersson_seed_pairing (w := 1) (by decide) n f hy
  simp only [Nat.reduceMul, Nat.sub_self, pow_zero, one_mul, Nat.cast_ofNat] at hh
  rw [hh, Complex.ofReal_mul, mul_assoc]
  ring

def gaussianRadial (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), Real.exp (-ε / y) * Real.exp (-(4 * Real.pi * n * y))

theorem integral_petersson_gaussianSeed {N n : ℕ} [NeZero N] (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (f : Forms N 2) :
    (∫ z in standardStrip, petersson 2 (gaussianSeed n ε) f z) =
      (gaussianRadial n ε : ℂ) * qCoefficient f n := by
  rw [integral_standardStrip_eq_iterated
    (integrableOn_petersson_gaussianSeed_standardStrip hn hε f)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
    horizontal_petersson_gaussianSeed_pairing n ε f hy), integral_mul_const,
    integral_complex_ofReal]
  rfl

theorem gaussianRadial_tendsto {n : ℕ} (hn : 0 < n) :
    Tendsto (gaussianRadial n) (𝓝[>] (0 : ℝ)) (𝓝 ((4 * Real.pi * n)⁻¹)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < 4 * Real.pi * n := by positivity
  have hi := scaled_powerExp_integrable_Ioi 0 ha
  simp only [pow_zero, one_mul] at hi
  have ht : Tendsto (fun ε : ℝ => ∫ y in Ioi (0 : ℝ),
      Real.exp (-ε / y) * Real.exp (-(4 * Real.pi * n * y))) (𝓝[>] 0)
      (𝓝 (∫ y in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi * n * y)))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ => Real.exp (-(4 * Real.pi * n * y)))
    · apply Filter.Eventually.of_forall
      intro ε
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      fun_prop (disch := aesop)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply mul_le_of_le_one_left (Real.exp_pos _).le
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hε.le) hy.le)
    · exact hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hc : Continuous (fun ε : ℝ => Real.exp (-ε / y) *
          Real.exp (-(4 * Real.pi * n * y))) := by fun_prop
      have hh : Tendsto (fun ε : ℝ => Real.exp (-ε / y) * Real.exp (-(4 * Real.pi * n * y)))
          (𝓝[>] 0) (𝓝 (Real.exp (-(0 : ℝ) / y) * Real.exp (-(4 * Real.pi * n * y)))) :=
        (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hh
  have he : (∫ y in Ioi (0 : ℝ), Real.exp (-(4 * Real.pi * n * y))) =
      (4 * Real.pi * n)⁻¹ := by
    have hh := scaled_powerExp_integral_Ioi 0 ha
    simpa using hh
  unfold gaussianRadial
  rwa [he] at ht

end

end Erdos287.HolomorphicPoincare
