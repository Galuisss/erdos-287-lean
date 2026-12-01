import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FiniteInverse

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory
open scoped SchwartzMap FourierTransform

 def typeIFirstPrincipalPhase (d c : ℕ) (A : ℤ) (z r h : ℕ) : ℂ :=
  if hq : 0 < d ^ 2 * r * c then
    letI : NeZero (d ^ 2 * r * c) := ⟨hq.ne'⟩
    Kloosterman.reciprocalPhase (d ^ 2 * r * c) (A * h) (z : ZMod (d ^ 2 * r * c))
  else 0

 theorem typeIFirstPrincipalPhase_norm_le (d c : ℕ) (A : ℤ) (z r h : ℕ) :
    ‖typeIFirstPrincipalPhase d c A z r h‖ ≤ 1 := by
  classical
  unfold typeIFirstPrincipalPhase
  split_ifs with hq
  · unfold Kloosterman.reciprocalPhase
    split_ifs <;> simp only [Kloosterman.stdAddChar_norm, norm_zero, le_refl, zero_le_one]
  · simp

 def typeIFirstPrincipalFourierRow (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ C₀ τ a : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (c : ℕ) (A : ℤ) (z : ℕ) : ℂ :=
  ∑ p ∈ typeIFirstRowCarrier R H F α β,
    squarefreeArithmeticFactor f (d * p.1) * ((R₀ / (p.1 : ℝ) : ℝ) : ℂ) *
      𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * ((p.2 : ℝ) / H₀) /
        (((p.1 : ℝ) / R₀) * ((c : ℝ) / C₀))) * typeIFirstPrincipalPhase d c A z p.1 p.2

 def typeIFirstPrincipalMellinRow (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (c : ℕ) (A : ℤ) (z : ℕ) : ℂ :=
  ∑ p ∈ typeIFirstRowCarrier R H F α β,
    typeIFirstMellinColumn f d R₀ H₀ ξ p.1 p.2 * typeIFirstPrincipalPhase d c A z p.1 p.2

 theorem typeIFirstPrincipalFourierRow_mellin (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, (r : ℝ) / R₀ ∈ Icc (1 : ℝ) 2)
    (hH : ∀ h ∈ H, (h : ℝ) / H₀ ∈ Icc (1 : ℝ) 2)
    (F : ℕ) [NeZero F] (α β : ZMod F) (c : ℕ) (hc : (c : ℝ) / C₀ ∈ Icc (1 : ℝ) 2)
    (A : ℤ) (z : ℕ) :
    typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c A z =
      ∫ ξ : ℝ, geometricMellinPhase (-ξ) ((c : ℝ) / C₀) *
        typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z *
        typeIFirstMellinDensity DICutoff.order τ a ξ := by
  have h := typeIFirstFourier_finite_mellin_inverse (typeIFirstRowCarrier R H F α β)
    DICutoff.order τ a ((c : ℝ) / C₀) (fun p ↦ (p.2 : ℝ) / H₀) (fun p ↦ (p.1 : ℝ) / R₀)
    (fun p ↦ squarefreeArithmeticFactor f (d * p.1) * ((R₀ / (p.1 : ℝ) : ℝ) : ℂ) *
      typeIFirstPrincipalPhase d c A z p.1 p.2)
    (fun p hp ↦ hH _ (mem_product.mp (mem_filter.mp hp).1).2)
    (fun p hp ↦ hR _ (mem_product.mp (mem_filter.mp hp).1).1) hc
  calc
    _ = ∑ p ∈ typeIFirstRowCarrier R H F α β,
        (squarefreeArithmeticFactor f (d * p.1) * ((R₀ / (p.1 : ℝ) : ℝ) : ℂ) *
          typeIFirstPrincipalPhase d c A z p.1 p.2) *
        𝓕 (twistedSchwartzPhi DICutoff.order τ) (a * ((p.2 : ℝ) / H₀) /
          (((p.1 : ℝ) / R₀) * ((c : ℝ) / C₀))) := by
      apply sum_congr rfl
      intro p hp
      ring
    _ = _ := by
      rw [h]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only
        congr 2
        apply sum_congr rfl
        intro p hp
        dsimp only [typeIFirstMellinColumn]
        ring

 theorem typeIFirstPrincipalMellinRow_density_integrable (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ C₀ τ a : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F)
    (c : ℕ) (A : ℤ) (z : ℕ) :
    Integrable (fun ξ : ℝ ↦ geometricMellinPhase (-ξ) ((c : ℝ) / C₀) *
      typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A z *
      typeIFirstMellinDensity DICutoff.order τ a ξ) := by
  have hI (p : ℕ × ℕ) : Integrable (fun ξ : ℝ ↦
      (squarefreeArithmeticFactor f (d * p.1) * ((R₀ / (p.1 : ℝ) : ℝ) : ℂ) *
        typeIFirstPrincipalPhase d c A z p.1 p.2) *
      (geometricMellinPhase ξ ((p.2 : ℝ) / H₀) * geometricMellinPhase (-ξ) ((p.1 : ℝ) / R₀) *
        geometricMellinPhase (-ξ) ((c : ℝ) / C₀) * typeIFirstMellinDensity DICutoff.order τ a ξ)) :=
    (typeIFirstMellinDensity_phase_integrable DICutoff.order τ a _ _ _).const_mul _
  convert integrable_finsetSum (typeIFirstRowCarrier R H F α β) (fun p _ ↦ hI p) using 1
  funext ξ
  dsimp only [typeIFirstPrincipalMellinRow]
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro p hp
  dsimp only [typeIFirstMellinColumn]
  ring

end

end Erdos287.PairPrimeMoment
