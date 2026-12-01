import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonReducedRows
import Mathlib.Algebra.Order.Floor.Ring

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def sharedCommonReducedScale (V d : ℕ) : ℕ := ⌈(V : ℝ) / d⌉₊

theorem sharedCommonReducedScale_pos (V d : ℕ) (hV : 0 < V) (hd : 0 < d) :
    0 < sharedCommonReducedScale V d := by
  apply Nat.ceil_pos.mpr
  exact div_pos (by exact_mod_cast hV) (by exact_mod_cast hd)

theorem sharedCommonReducedScale_le (V d : ℕ) (hd : 0 < d) :
    sharedCommonReducedScale V d ≤ V := by
  apply Nat.ceil_le.mpr
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_le_self (Nat.cast_nonneg V) hdR

theorem sharedCommonReducedScale_mul_bounds (V d : ℕ) (hd : 0 < d) :
    (V : ℝ) ≤ (d : ℝ) * sharedCommonReducedScale V d ∧
      (d : ℝ) * sharedCommonReducedScale V d < V + d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo := Nat.le_ceil ((V : ℝ) / d)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ (V : ℝ) / d by positivity)
  constructor
  · simpa only [sharedCommonReducedScale, mul_comm] using (div_le_iff₀ hdR).mp hlo
  · have hh := (mul_lt_mul_of_pos_right hhi hdR)
    dsimp [sharedCommonReducedScale]
    nlinarith only [hh, div_mul_cancel₀ (V : ℝ) hdR.ne']

theorem sharedCommonReducedCarrier_dyadic (Ns : Finset ℕ) (V d : ℕ) (hd : 0 < d)
    (hNs : Ns ⊆ Ico V (2 * V)) :
    sharedCommonReducedCarrier Ns d ⊆ Ico (sharedCommonReducedScale V d)
      (2 * sharedCommonReducedScale V d) := by
  intro n hn
  have hnV := mem_Ico.mp (hNs ((mem_sharedCommonReducedCarrier Ns d hd n).mp hn))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : (V : ℝ) ≤ (d : ℝ) * n := by exact_mod_cast hnV.1
  have hhi : (d : ℝ) * n < 2 * V := by exact_mod_cast hnV.2
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · apply Nat.ceil_le.mpr
    exact (div_le_iff₀ hdR).mpr (by simpa only [mul_comm] using hlo)
  · have hc := (sharedCommonReducedScale_mul_bounds V d hd).1
    have hnr : (n : ℝ) < 2 * sharedCommonReducedScale V d := by nlinarith only [hhi, hc, hdR]
    exact_mod_cast hnr

theorem sharedCommonReducedCarrier_fourier_bound (Ns : Finset ℕ) (V d : ℕ) (hd : 0 < d)
    (hNs : Ns ⊆ Ico V (2 * V)) :
    ∀ n ∈ sharedCommonReducedCarrier Ns d, n < 2 * sharedCommonReducedScale V d + 1 := by
  intro n hn
  exact (mem_Ico.mp (sharedCommonReducedCarrier_dyadic Ns V d hd hNs hn)).2.trans (Nat.lt_succ_self _)

theorem sharedShort_dyadic_gap_quotient_le (V S m n t s : ℕ) (hS : 0 < S)
    (hm : m ∈ Ico V (2 * V)) (hn : n ∈ Ico V (2 * V)) (hs : S ≤ s)
    (hgap : (m : ℤ) - n = (s : ℤ) * t) : t ≤ V / S := by
  have hnat : s * t ≤ V := by
    have hmZ : (m : ℤ) < 2 * V := by exact_mod_cast (mem_Ico.mp hm).2
    have hnZ : (V : ℤ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
    have hh : (s : ℤ) * t ≤ V := by omega
    exact_mod_cast hh
  apply (Nat.le_div_iff_mul_le hS).mpr
  simpa only [mul_comm] using (Nat.mul_le_mul_right t hs).trans hnat

theorem sharedCommonReducedCarrier_gap_quotient_le
    (Ns : Finset ℕ) (V d S m n t s : ℕ) (hd : 0 < d) (hS : 0 < S)
    (hNs : Ns ⊆ Ico V (2 * V))
    (hm : m ∈ sharedCommonReducedCarrier Ns d) (hn : n ∈ sharedCommonReducedCarrier Ns d)
    (hs : S ≤ s) (hgap : (m : ℤ) - n = (s : ℤ) * t) :
    t ≤ sharedCommonReducedScale V d / S :=
  sharedShort_dyadic_gap_quotient_le _ S m n t s hS
    (sharedCommonReducedCarrier_dyadic Ns V d hd hNs hm)
    (sharedCommonReducedCarrier_dyadic Ns V d hd hNs hn) hs hgap

end
end Erdos287.PairPrimeMoment
