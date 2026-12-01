import Erdos287.ClassicalDI.CorrectedBound.Closed

namespace Erdos287.ClassicalDI.TypeI

noncomputable section

open Finset Erdos287.PairPrimeMoment Erdos287.DIMellin CorrectedBound
open scoped SchwartzMap

theorem windowPNats_sum {E : Type*} [AddCommMonoid E] (V : ℝ) (G : ℕ → E) :
    (∑ v ∈ typeISecondWindowPNats V, G (v : ℕ)) = ∑ v ∈ frequencyWindow V, G v := by
  apply sum_bij (fun (v : ℕ+) _ => (v : ℕ))
  · intro v hv
    exact mem_subtype.mp hv
  · intro v hv w hw he
    exact Subtype.ext he
  · intro v hv
    exact ⟨⟨v, frequencyWindow_pos hv⟩, mem_subtype.mpr hv, rfl⟩
  · intro v hv
    rfl

def pinFirstUnit (u : ℕ+) (B : ℕ → ℤ → ℂ) (u' v : ℕ) (w : ℤ) : ℂ :=
  if u' = (u : ℕ) then B v w else 0

theorem pinFirstUnit_physical (ψ g : 𝓢(ℝ, ℂ)) (D C : ℝ)
    (Us Vs Cs : Finset ℕ+) (W : Finset ℤ) (u : ℕ+) (hu : u ∈ Us)
    (B : ℕ → ℤ → ℂ) :
    sharedShortPhysicalBlock ψ g D C Us Vs W Cs (fun u' v w => pinFirstUnit u B u' v w) =
      typeISecondSource ψ g D C u Vs W Cs (fun v w => B v w) := by
  classical
  unfold sharedShortPhysicalBlock pinFirstUnit typeISecondSource
  simp only [PNat.coe_inj, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero]
  rw [sum_ite_eq', ite_eq_left hu]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  congr 1
  apply sum_congr rfl
  intro c hc
  exact (typeISecondCellCount_eq_unmasked ψ g D C u v c w).symm

theorem pinFirstUnit_mass (Us Vs : Finset ℕ+) (W : Finset ℤ)
    (u : ℕ+) (hu : u ∈ Us) (B : ℕ → ℤ → ℂ) :
    DITail.coefficientMass Us Vs W (fun u' v w => pinFirstUnit u B u' v w) =
      ∑ v ∈ Vs, ∑ w ∈ W, ‖B v w‖ ^ 2 := by
  classical
  simp only [DITail.coefficientMass, pinFirstUnit, PNat.coe_inj, apply_ite norm,
    norm_zero, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_ite_irrel, sum_const_zero]
  rw [sum_ite_eq', ite_eq_left hu]

theorem fixedFirstSource_classical_bound_M0 {x U V D C Q : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (hlevel : 4 * (U * V) ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) (B : ℕ → ℤ → ℂ)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ x ^ (3 : ℕ)) :
    ‖typeISecondSource (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C u (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (typeISecondCompactPNats C) (fun v w => B v w)‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        correctedKSq U V Q C D *
          ∑ v ∈ typeISecondWindowPNats V, ∑ w ∈ sharedShortSignedWindow negativeW Q,
            ‖B v w‖ ^ 2 := by
  have hb := CorrectedBound.physical_classical_bound_M0 hx hU hV hQ hQL hD hDX
    hC hCX hUX hVX hQX hlevel negativeW (pinFirstUnit u B) hPL hYlo hYhi
  rw [pinFirstUnit_physical _ _ _ _ _ _ _ _ u hu B, pinFirstUnit_mass _ _ _ u hu B] at hb
  exact hb

theorem nativeFirstSource_classical_bound_M0 {x U V D C Q : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (hlevel : 4 * (U * V) ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ x ^ (3 : ℕ)) :
    ‖typeISecondSource (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C u (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (typeISecondCompactPNats C)
      (fun v w => typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w)‖ ^ 2 ≤
      Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 10 * DITail.omega) *
        correctedKSq U V Q C D *
          typeIFirstCoefficientEnergy f d R₀ H₀ ξ
            (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
              typeIFirstRowCarrier R H F α β) A) A := by
  apply (fixedFirstSource_classical_bound_M0 hx hU hV hQ hQL hD hDX hC hCX
    hUX hVX hQX hlevel negativeW u hu (typeIFirstNativeB f d R₀ H₀ ξ R H F α β A)
    hPL hYlo hYhi).trans
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg Threshold.spectralConstant_pos.le
      (Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _))
      (correctedKSq_nonneg (zero_lt_one.trans hU).le (zero_le_one.trans hV)
        (zero_le_one.trans hQ) (zero_le_one.trans hC) (zero_le_one.trans hD)))
  have henergy := typeIFirstNativeB_nondiagonal_box_le f d R₀ H₀ ξ R H F α β A
    (frequencyWindow V) (sharedShortSignedWindow negativeW Q)
    (fun w hw => sharedShortSignedWindow_ne_zero negativeW Q w hw)
  convert henergy using 1
  apply windowPNats_sum V
    (fun v => ∑ w ∈ sharedShortSignedWindow negativeW Q,
      ‖typeIFirstNativeB f d R₀ H₀ ξ R H F α β A v w‖ ^ 2)

end
end Erdos287.ClassicalDI.TypeI
