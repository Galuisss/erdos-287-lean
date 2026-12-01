import Erdos287.ClassicalDI.CorrectedBound.TailPayment
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Index

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment
open scoped SchwartzMap FourierTransform

def activeCompactModuli (C : ℝ) : Finset ℕ+ :=
  (typeISecondCompactPNats C).filter (fun c => (c : ℝ) ≤ 5 * C)

theorem schwartzPhi_zero_above {C : ℝ} (hC : 0 < C) (r : ℕ) (c : ℕ+)
    (hc : 5 * C < (c : ℝ)) : DICutoff.schwartzPhi r ((c : ℝ) / C) = 0 := by
  change (DICutoff.phi r ((c : ℝ) / C) : ℂ) = 0
  apply Complex.ofReal_eq_zero.mpr
  have hh := DICutoff.phi_derivative_zero_outside r 0
    (show (c : ℝ) / C ∉ Set.Icc (0 : ℝ) 5 by
      intro hn
      have hq := (lt_div_iff₀ hC).mpr hc
      linarith [hn.2])
  simpa only [iteratedDeriv_zero] using hh

theorem blockCount_active_moduli (r : ℕ) {D C : ℝ} (hC : 0 < C)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws (activeCompactModuli C) B =
    DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws (typeISecondCompactPNats C) B := by
  simp only [DIPoisson.blockCount, DIPoisson.blockCells, sum_product]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [activeCompactModuli, sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases hc : (c : ℝ) ≤ 5 * C
  · rw [if_pos hc]
  · rw [if_neg hc]
    simp only [DIPoisson.cellCount, schwartzPhi_zero_above hC r c (lt_of_not_ge hc),
      zero_mul, ite_self, mul_zero]

theorem blockFrequency_active_moduli (r : ℕ) {D C : ℝ} (hC : 0 < C)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) (h : ℤ) :
    DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws (activeCompactModuli C) B h =
    DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws (typeISecondCompactPNats C) B h := by
  simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [activeCompactModuli, sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases hc : (c : ℝ) ≤ 5 * C
  · rw [if_pos hc]
  · rw [if_neg hc]
    simp only [DIPoisson.cellFrequency, schwartzPhi_zero_above hC r c (lt_of_not_ge hc),
      zero_mul, ite_self, mul_zero]

theorem rounded_compact_tail_M0 {x D C U V W : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hWX : W ≤ x ^ (3 : ℕ))
    (Us Vs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight spectralLoss x V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h‖ ≤
      x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hC0 : 0 < C := by linarith
  have hh := rounded_tail_M0 hx hD hDX hC hCX hUX hVX hWX Us Vs (activeCompactModuli C)
    F hUs hVs (fun _ hc => (mem_filter.mp hc).2) hF B
  simpa only [blockCount_active_moduli _ hC0, blockFrequency_active_moduli _ hC0] using hh

end

end Erdos287.ClassicalDI.CorrectedBound
