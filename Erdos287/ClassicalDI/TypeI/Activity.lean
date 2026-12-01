import Erdos287.ClassicalDI.TypeI.SupportFilter

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem actualFirstIntervalBlock_interval_witness {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ)
    (hB : actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U R C V ≠ 0) :
    ∃ a : ActualAux A e N hN auxBlock, ∃ r ∈ R, ∃ c ∈ C,
      L a.val < (d * r) * (d * c) ∧ (d * r) * (d * c) ≤ U a.val := by
  classical
  by_contra he
  apply hB
  unfold actualFirstIntervalBlock actualFirstIntervalRow
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro c hc
  apply sum_eq_zero
  intro v hv
  have hz : (∑ r ∈ R, if L a.val < (d * r) * (d * c) ∧ (d * r) * (d * c) ≤ U a.val then
      actualFirstFourierModel A e N hN f DICutoff.order M twist H (d * c) a.val (d * r) v else 0) = 0 := by
    apply sum_eq_zero
    intro r hr
    exact ite_eq_right (fun hw => he ⟨a, r, hr, c, hc, hw⟩)
  rw [hz, mul_zero]

theorem actualFirstIntervalBlock_right_nonempty {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ)
    (hB : actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U R C V ≠ 0) :
    V.Nonempty := by
  classical
  by_contra he
  have hV : V = ∅ := not_nonempty_iff_eq_empty.mp he
  exact hB (by simp only [actualFirstIntervalBlock, hV, sum_empty, sum_const_zero])

theorem actualFirstIntervalBlock_main_witness {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    {x : ℝ} (hx : 1 < x) (f g : ArithmeticFunction ℂ)
    (auxBlock mainBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ) (R C V : Finset ℕ)
    (hB : actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H
      (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock) R C V ≠ 0) :
    ∃ r ∈ R, ∃ c ∈ C,
      x ^ dyadicLabelExponent x mainBlock ≤ ((d * r) * (d * c) : ℕ) ∧
        (((d * r) * (d * c) : ℕ) : ℝ) ≤ 2 * x ^ dyadicLabelExponent x mainBlock := by
  obtain ⟨a, r, hr, c, hc, hq⟩ := actualFirstIntervalBlock_interval_witness
    A e N hN f g auxBlock d β M twist H _ _ R C V hB
  have hqm := (mem_typeIMainCarrier_iff N mainBlock _).mpr hq
  have hq0 : 0 < (d * r) * (d * c) :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hqm).1).1).1
  have hb := dyadicSlice_positive_bounds _ hqm hq0
  refine ⟨r, hr, c, hc, ?_, ?_⟩
  · rw [rpow_dyadicLabelExponent hx]
    exact_mod_cast hb.1
  · rw [rpow_dyadicLabelExponent hx]
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using hb.2.le : (d * r) * (d * c) ≤ 2 * 2 ^ mainBlock)

end
end Erdos287.ClassicalDI.TypeI
