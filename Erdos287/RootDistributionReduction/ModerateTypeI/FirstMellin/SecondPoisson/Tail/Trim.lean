import Erdos287.DITail.Fixed
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Source

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

def typeISecondTailCTrim (C : ℝ) (Cs : Finset ℕ+) : Finset ℕ+ :=
  Cs.filter (fun c ↦ (c : ℝ) ≤ 5 * C)

theorem typeISecondTail_phi_zero {C : ℝ} (hC : 0 < C) (c : ℕ+)
    (hc : ¬ (c : ℝ) ≤ 5 * C) :
    DICutoff.schwartzPhi DICutoff.order ((c : ℝ) / C) = 0 := by
  have hh : 5 ≤ (c : ℝ) / C := (le_div_iff₀ hC).mpr (le_of_lt (lt_of_not_ge hc))
  simp only [DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_right hh, Complex.ofReal_zero]

theorem typeISecondTail_blockCount_trim {C : ℝ} (hC : 0 < C) (D : ℝ)
    (Us Vs : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs W Cs B =
      DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs W (typeISecondTailCTrim C Cs) B := by
  classical
  simp only [DIPoisson.blockCount, DIPoisson.blockCells, sum_product,
    typeISecondTailCTrim, sum_filter]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  apply sum_congr rfl
  intro c hc
  by_cases hh : (c : ℝ) ≤ 5 * C
  · simp only [hh, ite_true]
  · simp only [hh, ite_false]
    simp only [DIPoisson.cellCount, typeISecondTail_phi_zero hC c hh, zero_mul, ite_self, mul_zero]

theorem typeISecondTail_blockFrequency_trim {C : ℝ} (hC : 0 < C) (D : ℝ)
    (Us Vs : Finset ℕ+) (W : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) (h : ℤ) :
    DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs W Cs B h =
      DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs W (typeISecondTailCTrim C Cs) B h := by
  classical
  simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product,
    typeISecondTailCTrim, sum_filter]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro w hw
  apply sum_congr rfl
  intro c hc
  by_cases hh : (c : ℝ) ≤ 5 * C
  · simp only [hh, ite_true]
  · simp only [hh, ite_false]
    simp only [DIPoisson.cellFrequency, typeISecondTail_phi_zero hC c hh, zero_mul, ite_self, mul_zero]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeISecondTail_block_bound_M26 {N D C U V W₀ : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : 1 ≤ D) (hDn : D ≤ N) (hC : 1 ≤ C) (hCn : C ≤ N)
    (hU : 1 ≤ U) (hUn : U ≤ N) (hV : 1 ≤ V) (hVn : V ≤ N)
    (hW : 1 ≤ W₀) (hWn : W₀ ≤ N)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (Cs : Finset ℕ+)
    (hUs : ∀ u ∈ Us, (u : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, (v : ℝ) ≤ 2 * V) (hWs : (Ws.card : ℝ) ≤ 2 * W₀)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs Ws Cs B -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊DITail.height N V C D⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C Us Vs Ws Cs B h‖ ≤
      N ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs Ws B) := by
  have hC0 : 0 < C := by linarith
  rw [typeISecondTail_blockCount_trim hC0]
  rw [show (∑ h ∈ DIPoisson.finiteFrequencies ⌊DITail.height N V C D⌋₊,
      DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs Ws Cs B h) =
    ∑ h ∈ DIPoisson.finiteFrequencies ⌊DITail.height N V C D⌋₊,
      DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs Ws (typeISecondTailCTrim C Cs) B h from
      sum_congr rfl (fun h _ ↦ typeISecondTail_blockFrequency_trim hC0 D Us Vs Ws Cs B h)]
  exact DITail.fixed_tail_bound hN hD hDn hC hCn hU hUn hV hVn hW hWn
    Us Vs (typeISecondTailCTrim C Cs) Ws hUs hVs
    (fun c hc ↦ (mem_filter.mp hc).2) hWs B

end

end Erdos287.PairPrimeMoment
