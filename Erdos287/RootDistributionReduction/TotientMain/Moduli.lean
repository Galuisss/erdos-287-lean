import Erdos287.RootDistributionReduction.TotientMain.Arithmetic

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open MaynardSieve Finset

theorem coprimeModuli_iff {n : ℕ} (W : ℕ) (q : Fin n → ℕ) :
    CoprimeModuli W q ↔ (∀ j, W.Coprime (q j)) ∧ Pairwise (fun i j ↦ (q i).Coprime (q j)) := by
  constructor
  · intro h
    constructor
    · intro j
      exact h (i := 0) (j := j.succ) (Fin.ne_of_val_ne (by simp))
    · intro i j hij
      exact h (fun he ↦ hij (Fin.succ_inj.mp he))
  · rintro ⟨hW, hp⟩ i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · intro h; exact (h rfl).elim
      · intro _; exact hW j
    · intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · intro _; exact (hW i).symm
      · intro hij; exact hp (fun he ↦ hij (congrArg Fin.succ he))

theorem coprimeModuli_mul_iff {n : ℕ} (W r : ℕ) (q : Fin n → ℕ) :
    CoprimeModuli (W * r) q ↔ CoprimeModuli W q ∧ r.Coprime (∏ j, q j) := by
  rw [coprimeModuli_iff, coprimeModuli_iff, Nat.coprime_prod_right_iff]
  simp only [mem_univ, forall_true_left, Nat.coprime_mul_iff_left]
  rw [forall_and]
  tauto

theorem totient_product_of_coprimeModuli {n : ℕ} {W : ℕ} {q : Fin n → ℕ}
    (hc : CoprimeModuli W q) : (∏ j, q j).totient = ∏ j, (q j).totient := by
  apply ArithmeticFunction.IsMultiplicative.map_prod q ArithmeticFunction.isMultiplicative_totient
  intro i hi j hj hij
  exact ((coprimeModuli_iff W q).mp hc).2 hij

theorem base_coprime_product_of_coprimeModuli {n : ℕ} {W : ℕ} {q : Fin n → ℕ}
    (hc : CoprimeModuli W q) : W.Coprime (∏ j, q j) :=
  Nat.Coprime.prod_right (fun j _ ↦ ((coprimeModuli_iff W q).mp hc).1 j)

end

end Erdos287.PairPrimeMoment.TotientMain
