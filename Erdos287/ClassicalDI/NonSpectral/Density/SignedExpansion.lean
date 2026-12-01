import Erdos287.ClassicalDI.NonSpectral.Centering
import Erdos287.ClassicalDI.NonSpectral.Density.StageBounds
import Erdos287.RootDistributionReduction.TotientMain.ConvolutionIdentity

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open Erdos287.SinglePrimeMoment Erdos287.PairPrimeMoment Finset
open Erdos287.PairPrimeMoment.TotientMain

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualTwoStage_totient_main {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (∑ q ∈ SieveModel.actualCarrier A e N hN L R, SieveModel.complexCoefficient A e N hN L R q * (q.totient : ℂ)⁻¹) =
      (SieveModel.actualMain A e N hN L R : ℂ) := by
  simp only [SieveModel.actualMain, SieveModel.complexCoefficient_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, LinearSieve.primeDensity_apply,
    Complex.ofReal_inv, Complex.ofReal_natCast]

theorem actual_twoStage_rho_product_mem_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {r s : ℕ} (hr : SieveModel.complexCoefficient A e N hN L R r ≠ 0)
    (hs : SieveModel.actualRhoCoefficient A N s ≠ 0) : r * s ∈ SieveModel.fusedSieveCarrier N := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun hz ↦ hr (hz ▸ ArithmeticFunction.map_zero))
  have hs0 : 0 < s := Nat.pos_of_ne_zero (fun hz ↦ hs (hz ▸ ArithmeticFunction.map_zero))
  have hrreal : SieveModel.actualCoefficient A e N hN L R r ≠ 0 := by
    rw [SieveModel.complexCoefficient_apply] at hr
    exact Complex.ofReal_ne_zero.mp hr
  apply mem_Icc.mpr
  refine ⟨Nat.mul_pos hr0 hs0, Nat.le_floor ?_⟩
  have hsbound := (ClassicalDI.FactorableUpper.rhoExpandedCoefficient_support _ _ (by norm_num [δ])
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hs).2.1
  have hb := mul_le_mul (SieveModel.complexCoefficient_support_scale A e N hN L R hr) hsbound
    (Nat.cast_nonneg s) (by positivity : 0 ≤ N ^ bs)
  simpa only [Nat.cast_mul, ← Real.rpow_add (Threshold.pos_of_quarter_le hN)] using hb

/-- Exact centering of the original Γ density, keeping the signed θ and ρ coefficients. -/
theorem canonicalSignedMain_eq_stage_rho_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    canonicalSignedMain A e N hN L R =
      ∑ r ∈ SieveModel.actualCarrier A e N hN L R, ∑ s ∈ SieveModel.rhoSieveCarrier N,
        SieveModel.complexCoefficient A e N hN L R r * SieveModel.actualRhoCoefficient A N s *
          (Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (r * s) - (r.totient : ℂ)⁻¹ * Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) s) := by
  have hf : ∀ r, SieveModel.complexCoefficient A e N hN L R r ≠ 0 → r ∈ SieveModel.actualCarrier A e N hN L R := by
    intro r hr
    apply LinearSieve.twoStageCoefficient_support _ _ (fun _ hp ↦ largeStagePrimes_prime hp) _ _ _
    rw [SieveModel.complexCoefficient_apply] at hr
    exact Complex.ofReal_ne_zero.mp hr
  have hg : ∀ s, SieveModel.actualRhoCoefficient A N s ≠ 0 → s ∈ SieveModel.rhoSieveCarrier N := by
    intro s hs
    have hh := ClassicalDI.FactorableUpper.rhoExpandedCoefficient_support _ _ (by norm_num [δ]) (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hs
    exact mem_Icc.mpr ⟨hh.1, Nat.le_floor hh.2.1⟩
  have he := convolution_main_eq_rectangle (SieveModel.complexCoefficient A e N hN L R)
    (SieveModel.actualRhoCoefficient A N) (SieveModel.fusedSieveCarrier N) (SieveModel.actualCarrier A e N hN L R) (SieveModel.rhoSieveCarrier N)
    hf hg (fun r hr s hs ↦ actual_twoStage_rho_product_mem_fused A e N hN L R hr hs)
    (Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
  unfold canonicalSignedMain canonicalWeightedMain SieveModel.actualRhoTwoStageCoefficient
  rw [he, ← actualTwoStage_totient_main A e N hN L R]
  exact centered_rectangle_identity _ _ _ _ _ _


end
end Erdos287.ClassicalDI.NonSpectral.Density
