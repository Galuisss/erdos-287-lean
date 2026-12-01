import Erdos287.RootDistributionReduction.TotientMain.ConvolutionIdentity
import Erdos287.RootDistributionReduction.TotientMain.StageBounds
import Erdos287.RootDistributionReduction.CanonicalSignedCenter

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment Finset

attribute [local irreducible] sieveDimension M26

theorem actualTwoStage_totient_main {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (∑ q ∈ actualCarrier A e N hN L R, actualTwoStageComplexCoefficient A e N hN L R q * (q.totient : ℂ)⁻¹) =
      (actualTwoStageMain A e N hN L R : ℂ) := by
  have h := congrArg Complex.ofReal (actualCoefficient_main A e N hN L R)
  simp only [complex_finset_sum, Complex.ofReal_mul, LinearSieve.primeDensity_apply,
    Complex.ofReal_inv, Complex.ofReal_natCast] at h
  simpa only [actualTwoStageComplexCoefficient_apply] using h

theorem actual_twoStage_rho_product_mem_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {r s : ℕ} (hr : actualTwoStageComplexCoefficient A e N hN L R r ≠ 0)
    (hs : actualRhoCoefficient A N s ≠ 0) : r * s ∈ fusedSieveCarrier N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun hz ↦ hr (hz ▸ ArithmeticFunction.map_zero))
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun hz ↦ hs (hz ▸ ArithmeticFunction.map_zero))
  have hrreal : actualCoefficient A e N hN L R r ≠ 0 := by
    rw [actualTwoStageComplexCoefficient_apply] at hr
    exact Complex.ofReal_ne_zero.mp hr
  apply mem_Icc.mpr
  refine ⟨Nat.mul_pos hr0 hs0, Nat.le_floor ?_⟩
  have hsbound := (rhoExpandedCoefficient_support _ _ (by norm_num [sieveDelta])
    (one_lt_of_M26_quarter_le hN) hs).2.1
  have hb := mul_le_mul (actualCoefficient_support_scale A e N hN L R hrreal) hsbound
    (Nat.cast_nonneg s) (by positivity : 0 ≤ N ^ DispersionExponents.sieveLevel)
  simpa only [Nat.cast_mul, ← Real.rpow_add (pos_of_M26_quarter_le hN)] using hb

/-- Exact centering of the original Γ density, keeping the signed θ and ρ coefficients. -/
theorem canonicalSignedMain_eq_stage_rho_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    canonicalSignedMain A e N hN L R =
      ∑ r ∈ actualCarrier A e N hN L R, ∑ s ∈ rhoSieveCarrier N,
        actualTwoStageComplexCoefficient A e N hN L R r * actualRhoCoefficient A N s *
          (canonicalRetainedMain A e N hN (r * s) - (r.totient : ℂ)⁻¹ * canonicalRetainedMain A e N hN s) := by
  have hf : ∀ r, actualTwoStageComplexCoefficient A e N hN L R r ≠ 0 → r ∈ actualCarrier A e N hN L R := by
    intro r hr
    apply LinearSieve.twoStageCoefficient_support _ _ (fun _ hp ↦ largeStagePrimes_prime hp) _ _ _
    rw [actualTwoStageComplexCoefficient_apply] at hr
    exact Complex.ofReal_ne_zero.mp hr
  have hg : ∀ s, actualRhoCoefficient A N s ≠ 0 → s ∈ rhoSieveCarrier N := by
    intro s hs
    have hh := rhoExpandedCoefficient_support _ _ (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) hs
    exact mem_Icc.mpr ⟨hh.1, Nat.le_floor hh.2.1⟩
  have he := convolution_main_eq_rectangle (actualTwoStageComplexCoefficient A e N hN L R)
    (actualRhoCoefficient A N) (fusedSieveCarrier N) (actualCarrier A e N hN L R) (rhoSieveCarrier N)
    hf hg (fun r hr s hs ↦ actual_twoStage_rho_product_mem_fused A e N hN L R hr hs)
    (canonicalRetainedMain A e N hN)
  unfold canonicalSignedMain canonicalWeightedMain actualRhoTwoStageCoefficient
  rw [he, ← actualTwoStage_totient_main A e N hN L R]
  exact centered_rectangle_identity _ _ _ _ _ _

end

end Erdos287.PairPrimeMoment.TotientMain
