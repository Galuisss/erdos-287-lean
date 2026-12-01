import Erdos287.RootDistributionReduction.GammaDispersion.Frequencies

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem summable_nonzero_frequency {F : ℤ → ℂ} (hF : Summable F) :
    Summable (fun h : ℤ ↦ if h = 0 then 0 else F h) := by
  apply Summable.of_norm
  apply hF.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro h
  split_ifs
  · simpa only [norm_zero] using norm_nonneg (F h)
  · exact le_rfl

theorem nonzero_four_tsum (F A B C D : ℤ → ℂ)
    (hA : Summable A) (hB : Summable B) (hC : Summable C) (hD : Summable D)
    (he : ∀ h, F h = A h - B h - C h + D h) :
    (∑' h : ℤ, if h = 0 then 0 else F h) =
      (∑' h : ℤ, if h = 0 then 0 else A h) - (∑' h : ℤ, if h = 0 then 0 else B h) -
        (∑' h : ℤ, if h = 0 then 0 else C h) + (∑' h : ℤ, if h = 0 then 0 else D h) := by
  have hA' := summable_nonzero_frequency hA
  have hB' := summable_nonzero_frequency hB
  have hC' := summable_nonzero_frequency hC
  have hD' := summable_nonzero_frequency hD
  calc
    _ = ∑' h : ℤ, ((if h = 0 then 0 else A h) - (if h = 0 then 0 else B h) -
        (if h = 0 then 0 else C h) + (if h = 0 then 0 else D h)) := by
      apply tsum_congr
      intro h
      by_cases hh : h = 0
      · simp only [hh, ite_true, sub_self, sub_zero, add_zero]
      · simp only [hh, ite_false, he h]
    _ = _ := by
      rw [((hA'.sub hB').sub hC').tsum_add hD', (hA'.sub hB').tsum_sub hC', hA'.tsum_sub hB']

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L₀ R₀ : ℕ) (P : Finset (ℕ × ℕ))

def actualGammaPairCarrierTermFrequency (mode : Bool × Bool) (rPhi r : ℕ)
    {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  actualPairCarrierTermFrequency (A := A) (e := e)
    (S := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (T := fusedSieveCarrier N) (short := 1) mode P hN (gammaLargeCoefficient A e N hN L₀ R₀)
      rPhi r hM w L R V β h

def actualGammaPairCarrierTermNonzero (mode : Bool × Bool) (rPhi r : ℕ)
    {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑' h : ℤ, if h = 0 then 0 else
    actualGammaPairCarrierTermFrequency A e hN L₀ R₀ P mode rPhi r hM w L R V β h

theorem actualGammaPairCarrierTermFrequency_summable (mode : Bool × Bool) (rPhi r : ℕ)
    {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (actualGammaPairCarrierTermFrequency A e hN L₀ R₀ P mode rPhi r hM w L R V β) :=
  actualPairCarrierTermFrequency_summable mode P hN (gammaLargeCoefficient A e N hN L₀ R₀)
    rPhi r hM w L R V β

/-- The actual signed nonzero Γ functional, with every root and original product
window, splits into its progression square, two mixed terms, and unit mean square. -/
theorem actualGammaPairCarrierNonzero_four_terms (rPhi r : ℕ)
    {M : ℝ} (hM : 0 < M) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualGammaPairCarrierNonzero A e hN L₀ R₀ P rPhi r hM w L R V β =
      actualGammaPairCarrierTermNonzero A e hN L₀ R₀ P (true, true) rPhi r hM w L R V β -
        actualGammaPairCarrierTermNonzero A e hN L₀ R₀ P (true, false) rPhi r hM w L R V β -
        actualGammaPairCarrierTermNonzero A e hN L₀ R₀ P (false, true) rPhi r hM w L R V β +
        actualGammaPairCarrierTermNonzero A e hN L₀ R₀ P (false, false) rPhi r hM w L R V β := by
  apply nonzero_four_tsum _ _ _ _ _
    (actualGammaPairCarrierTermFrequency_summable A e hN L₀ R₀ P (true, true) rPhi r hM w L R V β)
    (actualGammaPairCarrierTermFrequency_summable A e hN L₀ R₀ P (true, false) rPhi r hM w L R V β)
    (actualGammaPairCarrierTermFrequency_summable A e hN L₀ R₀ P (false, true) rPhi r hM w L R V β)
    (actualGammaPairCarrierTermFrequency_summable A e hN L₀ R₀ P (false, false) rPhi r hM w L R V β)
  intro h
  exact actualPairCarrierUnitFrequency_four_terms P hN (gammaLargeCoefficient A e N hN L₀ R₀)
    rPhi r hM w L R V β h

end

end Erdos287.PairPrimeMoment
