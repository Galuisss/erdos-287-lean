import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GramCompletion
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CommonDensity

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

 theorem typeISecondCutoffSquareSource_norm_phi (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (B : ℤ)
    (D C : ℝ) (u : ℕ+) (Cs : Finset ℕ+) :
    ‖typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β B
      (DICutoff.schwartzPhi DICutoff.order) D C u Cs‖ =
      ∑ c ∈ Cs, DICutoff.phi DICutoff.order ((c : ℝ) / C) *
        ∑ n ∈ Icc 0 ⌈5 * D⌉₊, DICutoff.phi DICutoff.order ((n : ℝ) / D) *
          ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c B ((u : ℕ) * n)‖ ^ 2 := by
  have hh := finite_nonnegative_gram_norm (Cs ×ˢ Icc 0 ⌈5 * D⌉₊)
    (fun p ↦ DICutoff.phi DICutoff.order ((p.1 : ℝ) / C) * DICutoff.phi DICutoff.order ((p.2 : ℝ) / D))
    (fun p ↦ typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β p.1 B ((u : ℕ) * p.2))
    (fun p hp ↦ mul_nonneg (DICutoff.phi_bounds _ _).1 (DICutoff.phi_bounds _ _).1)
  simpa only [sum_product, typeISecondCutoffSquareSource, DICutoff.schwartzPhi_apply,
    Complex.ofReal_mul, mul_sum, mul_assoc] using hh

 theorem typeISecondCutoffSquareSource_norm_integrable (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r)
    (F : ℕ) [NeZero F] (α β : ZMod F) (B : ℤ) (D C : ℝ) (u : ℕ+) (Cs : Finset ℕ+) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2)⁻¹ *
      ‖typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β B
        (DICutoff.schwartzPhi DICutoff.order) D C u Cs‖) := by
  have hi := integrable_finsetSum Cs (fun c hc ↦ integrable_finsetSum (Icc 0 ⌈5 * D⌉₊)
    (fun n hn ↦ ((typeIFirstPrincipalMellinRow_cauchy_integrable f d R₀ H₀ hR₀ R H hR F α β c B ((u : ℕ) * n)).const_mul
      (DICutoff.phi DICutoff.order ((n : ℝ) / D))).const_mul
      (DICutoff.phi DICutoff.order ((c : ℝ) / C))))
  convert hi using 1
  funext ξ
  rw [typeISecondCutoffSquareSource_norm_phi]
  simp only [mul_sum]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro n hn
  ring

end

end Erdos287.PairPrimeMoment
