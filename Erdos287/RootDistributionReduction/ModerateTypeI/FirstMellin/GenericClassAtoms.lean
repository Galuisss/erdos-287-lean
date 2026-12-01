import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GenericClassFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

 def typeIFirstFourierColumn (f : ArithmeticFunction ℂ) (d c : ℕ) (R₀ H₀ C₀ τ a : ℝ)
    (A : ℤ) (z r h : ℕ) : ℂ :=
  squarefreeArithmeticFactor f (d * r) * ((R₀ / (r : ℝ) : ℝ) : ℂ) *
    (𝓕 (twistedSchwartzPhi DICutoff.order τ))
      (a * ((h : ℝ) / H₀) / (((r : ℝ) / R₀) * ((c : ℝ) / C₀))) *
    typeIFirstPrincipalPhase d c A z r h


 def typeIFirstRootClassFourierAtom {ι : Type*} (S : Finset ι) (W : ι → ℂ)
    (F : ℕ) [NeZero F] (κ : ι → ZMod F → ZMod F → ℂ)
    (f : ArithmeticFunction ℂ) (d c : ℕ) (R₀ H₀ C₀ τ a : ℝ) (A : ℤ) (z r h : ℕ) : ℂ :=
  ∑ b ∈ S, W b * (κ b (r : ZMod F) (h : ZMod F) *
    typeIFirstFourierColumn f d c R₀ H₀ C₀ τ a A z r h)

 theorem typeIFirstClassFourierSum_eq_atoms {ι : Type*} (S : Finset ι) (W : ι → ℂ)
    (F : ℕ) [NeZero F] (κ : ι → ZMod F → ZMod F → ℂ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ)
    (c : ℕ) (A : ℤ) (z : ℕ) :
    typeIFirstClassFourierSum S W F κ f d R₀ H₀ C₀ τ a R H c A z =
      ∑ r ∈ R, ∑ h ∈ H, typeIFirstRootClassFourierAtom S W F κ f d c R₀ H₀ C₀ τ a A z r h := by
  unfold typeIFirstClassFourierSum typeIFirstRootClassFourierAtom typeIFirstFourierColumn
  simp only [sum_product, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]

end

end Erdos287.PairPrimeMoment
