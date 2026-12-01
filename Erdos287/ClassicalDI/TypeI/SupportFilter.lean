import Erdos287.ClassicalDI.TypeI.IntervalDyadic

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem actualFirstLabelFunctional_zero_of_coefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r : ℕ) (hf : f r = 0)
    (G : (q : ℕ) → [NeZero q] → ℕ → ℂ) :
    actualFirstLabelFunctional A e N hN f short aux r G = 0 := by
  classical
  unfold actualFirstLabelFunctional
  split_ifs with h
  · simp only [retainedRootWFWeight, squarefreeArithmeticFactor_apply, hf, ite_self,
      mul_zero, zero_mul, sum_const_zero]
  · rfl

theorem actualFirstFourierModel_zero_of_coefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M twist H : ℝ) (short aux r v : ℕ) (hf : f r = 0) :
    actualFirstFourierModel A e N hN f order M twist H short aux r v = 0 :=
  actualFirstLabelFunctional_zero_of_coefficient A e N hN f short aux r hf _

theorem actualFirstIntervalAtom_zero_left {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (r c v : ℕ) (hf : f (d * r) = 0) :
    actualFirstIntervalAtom A e N hN f g auxBlock d β M twist H L U r c v = 0 := by
  classical
  unfold actualFirstIntervalAtom
  simp only [actualFirstFourierModel_zero_of_coefficient A e N hN f DICutoff.order M twist H
    (d * c) _ (d * r) v hf, ite_self, mul_zero, sum_const_zero]

theorem actualFirstIntervalAtom_zero_short {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (r c v : ℕ) (hg : g (d * c) = 0) :
    actualFirstIntervalAtom A e N hN f g auxBlock d β M twist H L U r c v = 0 := by
  classical
  unfold actualFirstIntervalAtom
  simp only [squarefreeArithmeticFactor_apply, hg, ite_self, zero_mul, sum_const_zero]

theorem actualFirstIntervalAtom_zero_right {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (r c v : ℕ) (hβ : β v = 0) :
    actualFirstIntervalAtom A e N hN f g auxBlock d β M twist H L U r c v = 0 := by
  classical
  unfold actualFirstIntervalAtom
  simp only [hβ, mul_zero, zero_mul, sum_const_zero]

theorem actualFirstIntervalBlock_filter_support {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (auxBlock d : ℕ) (β : ℕ → ℂ) (M twist H : ℝ)
    (L U : ℕ → ℕ) (R C V : Finset ℕ) :
    actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U R C V =
      actualFirstIntervalBlock A e N hN f g auxBlock d β M twist H L U
        (R.filter (fun r => f (d * r) ≠ 0)) (C.filter (fun c => g (d * c) ≠ 0))
        (V.filter (fun v => β v ≠ 0)) := by
  classical
  rw [actualFirstIntervalBlock_eq_atoms, actualFirstIntervalBlock_eq_atoms]
  symm
  apply (sum_subset (filter_subset _ _) ?_).trans
  · apply sum_congr rfl
    intro r hr
    apply (sum_subset (filter_subset _ _) ?_).trans
    · apply sum_congr rfl
      intro c hc
      apply sum_subset (filter_subset _ _)
      intro v hv hn
      have hz : β v = 0 := by simpa only [mem_filter, hv, true_and, not_not] using hn
      exact actualFirstIntervalAtom_zero_right A e N hN f g auxBlock d β M twist H L U r c v hz
    · intro c hc hn
      have hz : g (d * c) = 0 := by simpa only [mem_filter, hc, true_and, not_not] using hn
      simp only [actualFirstIntervalAtom_zero_short A e N hN f g auxBlock d β M twist H L U r c _ hz,
        sum_const_zero]
  · intro r hr hn
    have hz : f (d * r) = 0 := by simpa only [mem_filter, hr, true_and, not_not] using hn
    simp only [actualFirstIntervalAtom_zero_left A e N hN f g auxBlock d β M twist H L U r _ _ hz,
      sum_const_zero]

end
end Erdos287.ClassicalDI.TypeI
