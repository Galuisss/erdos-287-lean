import Erdos287.RootDistributionReduction.PrefixZeroMode.UnsplitGammaZero
import Erdos287.RootDistributionReduction.PrefixZeroMode.CarrierFirstCauchy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L₀ R₀ : ℕ) (P : Finset (ℕ × ℕ))

def actualGammaPairCarrierUnitRow (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) : ℂ :=
  actualPairCarrierUnitShortRow (A := A) (e := e)
    (S := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (T := fusedSieveCarrier N) (short := 1) P hN (gammaLargeCoefficient A e N hN L₀ R₀) V β u

def actualGammaPairCarrierUnitCutoff (rPhi r Y : ℕ) (M w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  actualPairCarrierUnitCutoff (A := A) (e := e)
    (S := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (T := fusedSieveCarrier N) (short := 1) P hN (gammaLargeCoefficient A e N hN L₀ R₀)
      rPhi r Y M w L R V β

def actualGammaPairCarrierUnitFrequency (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  actualPairCarrierUnitFrequency (A := A) (e := e)
    (S := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support)
    (T := fusedSieveCarrier N) (short := 1) P hN (gammaLargeCoefficient A e N hN L₀ R₀)
      rPhi r hM w L R V β h

def actualGammaPairCarrierNonzero (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ)
    (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑' h : ℤ, if h = 0 then 0 else
    actualGammaPairCarrierUnitFrequency A e hN L₀ R₀ P rPhi r hM w L R V β h

theorem actualGammaPairCarrierUnitCutoff_zero_nonzero (rPhi r Y : ℕ) {M : ℝ}
    (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ)) (w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) :
    actualGammaPairCarrierUnitCutoff A e hN L₀ R₀ P rPhi r Y M w L R V β =
      actualGammaPairCarrierUnitZero A e hN L₀ R₀ P rPhi r M w L R V β +
        actualGammaPairCarrierNonzero A e hN L₀ R₀ P rPhi r hM w L R V β :=
  actualPairCarrierUnitCutoff_zero_nonzero P hN (gammaLargeCoefficient A e N hN L₀ R₀)
    rPhi r Y hM hY w L R V β

theorem actualGammaPairCarrierUnitRow_first_cauchy (r Y : ℕ) {M : ℝ}
    (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ)) (w L R : ℝ)
    (V U : Finset ℕ) (β α : ℕ → ℂ)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4) :
    ‖∑ u ∈ U, α u * actualGammaPairCarrierUnitRow A e hN L₀ R₀ P V
      (smoothProductWindowCoefficient r w L R u β) u‖ ^ (2 : ℕ) ≤
      (∑ u ∈ U, ‖α u‖ ^ (2 : ℕ)) *
        (actualGammaPairCarrierUnitCutoff A e hN L₀ R₀ P DICutoff.order r Y M w L R V β).re :=
  actualPairCarrierUnitRow_first_cauchy P hN (gammaLargeCoefficient A e N hN L₀ R₀)
    r Y hM hY w L R V U β α hU

theorem actualGammaPairCarrierUnitRow_first_split (r Y : ℕ) {M : ℝ}
    (hM : 0 < M) (hY : 5 * M ≤ (Y : ℝ)) (w L R : ℝ)
    (V U : Finset ℕ) (β α : ℕ → ℂ)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4) :
    ‖∑ u ∈ U, α u * actualGammaPairCarrierUnitRow A e hN L₀ R₀ P V
      (smoothProductWindowCoefficient r w L R u β) u‖ ^ (2 : ℕ) ≤
      (∑ u ∈ U, ‖α u‖ ^ (2 : ℕ)) *
        (‖actualGammaPairCarrierUnitZero A e hN L₀ R₀ P DICutoff.order r M w L R V β‖ +
          (actualGammaPairCarrierNonzero A e hN L₀ R₀ P DICutoff.order r hM w L R V β).re) := by
  have hh := actualGammaPairCarrierUnitRow_first_cauchy A e hN L₀ R₀ P r Y hM hY w L R V U β α hU
  rw [actualGammaPairCarrierUnitCutoff_zero_nonzero A e hN L₀ R₀ P DICutoff.order r Y hM hY] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Complex.add_re]
  exact add_le_add (Complex.re_le_norm _) le_rfl

end

end Erdos287.PairPrimeMoment
