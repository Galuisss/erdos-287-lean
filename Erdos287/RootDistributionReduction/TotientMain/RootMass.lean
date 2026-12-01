import Erdos287.RootDistributionReduction.TotientMain.RootCRT

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment MaynardSieve Finset

theorem retainedRootCoefficient_sum {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux : ℕ)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j)
    (haux : aux.Coprime (preSieveModulus U A.modulus)) :
    (∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a haux) =
      ∑ p ∈ lam.support ×ˢ lam.support,
        if (∏ j, Nat.lcm (p.1 j) (p.2 j)) = aux ∧
          CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (p.1 j) (p.2 j))
        then lam p.1 * lam p.2 else 0 := by
  classical
  have hrange : (∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a haux) =
      ∑ a ∈ range aux, retainedRootCoefficient A U e lam aux a haux := by
    apply sum_subset (filter_subset _ _)
    intro a ha hn
    by_contra hc
    exact hn (mem_filter.mpr ⟨ha, retainedRootCoefficient_root A U e lam aux a haux hc⟩)
  rw [hrange]
  simp only [retainedRootCoefficient, retainedLabelCoefficient, retainedLabelFiber, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hd := (mem_product.mp hp).1
  have hf := (mem_product.mp hp).2
  by_cases hprod : (∏ j, Nat.lcm (p.1 j) (p.2 j)) = aux
  · have he (a : ℕ) :
        (if (∀ i, Nat.lcm (p.1 i) (p.2 i) ∣ A.primeForm (e (.inr i))
          (retainedRootRepresentative A U aux a haux)) ∧ (∏ i, Nat.lcm (p.1 i) (p.2 i)) = aux
          then lam p.1 * lam p.2 else 0) =
        lam p.1 * lam p.2 * (if (∀ i, Nat.lcm (p.1 i) (p.2 i) ∣ A.primeForm (e (.inr i))
          (retainedRootRepresentative A U aux a haux)) then 1 else 0) := by
      by_cases hroot : ∀ i, Nat.lcm (p.1 i) (p.2 i) ∣ A.primeForm (e (.inr i))
        (retainedRootRepresentative A U aux a haux)
      · rw [if_pos ⟨hroot, hprod⟩, if_pos hroot, mul_one]
      · rw [if_neg (fun h ↦ hroot h.1), if_neg hroot, mul_zero]
    simp_rw [he]
    rw [← mul_sum, retained_root_indicator_sum A U e p.1 p.2 aux hprod
      (fun j ↦ Nat.lcm_pos (hpos p.1 hd j) (hpos p.2 hf j)) haux]
    by_cases hc : CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) <;>
      simp only [hprod, hc, and_self, true_and, ite_true, ite_false, mul_zero, mul_one]
  · simp only [hprod, and_false, false_and, ite_false, sum_const_zero]

end

end Erdos287.PairPrimeMoment.TotientMain
