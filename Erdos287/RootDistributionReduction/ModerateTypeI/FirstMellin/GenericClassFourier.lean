import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootCauchy
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.Rows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order
set_option linter.constructorNameAsVariable false

 def typeIFirstClassFourierSum {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (F : ℕ) [NeZero F] (κ : ι → ZMod F → ZMod F → ℂ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ) (c : ℕ) (A : ℤ) (z : ℕ) : ℂ :=
  ∑ b ∈ S, C b * ∑ p ∈ R ×ˢ H, κ b (p.1 : ZMod F) (p.2 : ZMod F) *
    (squarefreeArithmeticFactor f (d * p.1) * ((R₀ / (p.1 : ℝ) : ℝ) : ℂ) *
      (𝓕 (twistedSchwartzPhi DICutoff.order τ))
        (a * ((p.2 : ℝ) / H₀) / (((p.1 : ℝ) / R₀) * ((c : ℝ) / C₀))) *
      typeIFirstPrincipalPhase d c A z p.1 p.2)

 theorem typeIFirstClassFourierSum_cauchy {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (F : ℕ) [NeZero F] (κ : ι → ZMod F → ZMod F → ℂ)
    (hκ : ∀ b ∈ S, ∀ α β, ‖κ b α β‖ ≤ 1)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ) (c : ℕ) (A : ℤ) (z : ℕ) :
    ‖typeIFirstClassFourierSum S C F κ f d R₀ H₀ C₀ τ a R H c A z‖ ^ 2 ≤
      (∑ b ∈ S, ‖C b‖) ^ 2 * ((F : ℝ) * (min F H.card : ℕ)) *
        ∑ α : ZMod F, ∑ β : ZMod F, ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A z‖ ^ 2 := by
  unfold typeIFirstClassFourierSum typeIFirstPrincipalFourierRow
  with_reducible
    exact finite_root_class_cauchy S C R H F κ hκ
      (fun p : ℕ × ℕ ↦ squarefreeArithmeticFactor f (d * p.1) * ((R₀ / (p.1 : ℝ) : ℝ) : ℂ) *
        (𝓕 (twistedSchwartzPhi DICutoff.order τ))
          (a * ((p.2 : ℝ) / H₀) / (((p.1 : ℝ) / R₀) * ((c : ℝ) / C₀))) *
        typeIFirstPrincipalPhase d c A z p.1 p.2)

end

end Erdos287.PairPrimeMoment
