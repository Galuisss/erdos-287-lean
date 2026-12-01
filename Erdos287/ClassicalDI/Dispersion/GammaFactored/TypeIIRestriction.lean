import Erdos287.ClassicalDI.Dispersion.GammaFactored.SharedRow
import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIActivity
import Erdos287.ClassicalDI.SharedShort.WFRow
import Erdos287.RootDistributionReduction.TypeIVeryLongWindow

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  actualDensityLabels retainedAuxiliaryRoots SieveModel.markedCoefficients retainedLabelCarrier

theorem unitShortLabel_zero_of_not_typeIWF {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ArithmeticFunction ℂ) (s aux r : ℕ) (hp : (r * s, aux) ∈ P)
    (hr : r ∉ typeIWFCarrier N) (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    unitShortLabel A e N hN f s aux r V β u = 0 := by
  classical
  by_cases hg : poissonLabelGood A e N s aux r
  · exfalso
    apply hr
    have hr0 : 0 < r := by
      by_contra hn
      have hz : r = 0 := Nat.eq_zero_of_not_pos hn
      have hh := hg.2.2.2.1
      simpa only [hz, zero_mul, lt_self_iff_false] using hh
    have hs1 : 1 ≤ s := by
      have hs0 : s ≠ 0 := by
        intro hz
        have hh := hg.2.2.2.1
        simpa only [hz, mul_zero, lt_self_iff_false] using hh
      omega
    have hrq : r ≤ r * s := by simpa only [mul_one] using Nat.mul_le_mul_left r hs1
    change r ∈ Icc 1 ⌊N ^ (27 / 50 : ℝ)⌋₊
    apply mem_Icc.mpr
    refine ⟨hr0, Nat.le_floor ?_⟩
    exact (by exact_mod_cast hrq : (r : ℝ) ≤ (r * s : ℕ)).trans (hP _ hp)
  · simp only [unitShortLabel, dite_eq_right hg]

theorem actualPairCarrierUnitShortRow_restrict_typeI {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ArithmeticFunction ℂ) (Aux T : Finset ℕ) (s : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (u : ℕ) :
    SharedShort.actualPairCarrierUnitShortRow (A := A) (e := e) (S := Aux) (T := T) (short := s) P hN f V β u =
      SharedShort.actualPairCarrierUnitShortRow (A := A) (e := e) (S := Aux)
        (T := T ∩ typeIWFCarrier N) (short := s) P hN f V β u := by
  classical
  rw [actualPairCarrierUnitShortRow_eq_labels, actualPairCarrierUnitShortRow_eq_labels]
  apply sum_congr rfl
  intro aux haux
  symm
  apply sum_subset inter_subset_left
  intro r hr hn
  have hrnot : r ∉ typeIWFCarrier N := fun hh => hn (mem_inter.mpr ⟨hr, hh⟩)
  by_cases hp : (r * s, aux) ∈ P
  · rw [ite_eq_left hp]
    exact unitShortLabel_zero_of_not_typeIWF A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) P hP f s aux r hp hrnot V β u
  · exact ite_eq_right hp

theorem actualWFRow_restrict_typeI {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f g : ArithmeticFunction ℂ) (C U T V : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) :
    SharedShort.actualWFRow A e N hN P f g C U T V α β =
      SharedShort.actualWFRow A e N hN P f g C U (T ∩ typeIWFCarrier N) V α β := by
  unfold SharedShort.actualWFRow
  apply sum_congr rfl
  intro s hs
  congr 1
  apply sum_congr rfl
  intro u hu
  congr 1
  exact actualPairCarrierUnitShortRow_restrict_typeI A e N hN P hP (coprimeWFFactor f s)
    (P.image Prod.snd) T s V (β u) u

theorem actualGammaWFRow_restrict_typeI {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f g : ArithmeticFunction ℂ) (C U T V : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) :
    SharedShort.actualWFRow A e N hN (gammaDyadicPairCarrier e N hN auxBlock mainBlock) f g C U T V α β =
      SharedShort.actualWFRow A e N hN (gammaDyadicPairCarrier e N hN auxBlock mainBlock)
        f g C U (T ∩ typeIWFCarrier N) V α β := by
  exact actualWFRow_restrict_typeI A e N hN _
    (fun p hp => by simpa only [show (54 / 100 : ℝ) = 27 / 50 by norm_num] using gammaPair_main_le_fiftyFour hN hp) f g C U T V α β

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
