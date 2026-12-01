import Erdos287.RootDistributionReduction.HBFactorBoxes

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem arithmetic_prod_support_bounds {ι : Type*} (S : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (lo hi : ι → ℕ)
    (hf : ∀ i ∈ S, ∀ n, f i n ≠ 0 → lo i ≤ n ∧ n ≤ hi i) :
    ∀ n, (∏ i ∈ S, f i) n ≠ 0 → (∏ i ∈ S, lo i) ≤ n ∧ n ≤ ∏ i ∈ S, hi i := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro n hn
    simp only [Finset.prod_empty, ArithmeticFunction.one_apply] at hn ⊢
    have hn1 : n = 1 := by by_contra h; exact hn (ite_eq_right h)
    subst n
    exact ⟨le_rfl, le_rfl⟩
  | insert i S hiS ih =>
    intro n hn
    rw [Finset.prod_insert hiS, ArithmeticFunction.mul_apply] at hn
    obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hleft, hright⟩ := mul_ne_zero_iff.mp hterm
    have hbi := hf i (Finset.mem_insert_self _ _) p.1 hleft
    have hbS := ih (fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)) p.2 hright
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [Finset.prod_insert hiS, Finset.prod_insert hiS]
    exact ⟨(Nat.mul_le_mul hbi.1 hbS.1).trans_eq hprod,
      hprod.symm ▸ Nat.mul_le_mul hbi.2 hbS.2⟩

def factorBoxLower {r : ℕ} (box : Fin r → ℕ) : ℕ := ∏ i, 2 ^ box i

theorem dyadic_product_support {r m : ℕ} (f : Fin r → ArithmeticFunction ℝ) (box : Fin r → ℕ)
    (hm : (∏ i, dyadicArithmeticFactor (f i) (box i)) m ≠ 0) :
    factorBoxLower box ≤ m ∧ m ≤ factorBoxLower box * 2 ^ r := by
  have hbound := arithmetic_prod_support_bounds Finset.univ
    (fun i ↦ dyadicArithmeticFactor (f i) (box i)) (fun i ↦ 2 ^ box i) (fun i ↦ 2 ^ (box i + 1))
    (fun i hi n hn ↦ by
      have hmem : n ∈ Finset.Ico (2 ^ box i) (2 ^ (box i + 1)) := by
        by_contra hnot
        exact hn (ite_eq_right hnot)
      exact ⟨(Finset.mem_Ico.mp hmem).1, (Finset.mem_Ico.mp hmem).2.le⟩) m hm
  refine ⟨hbound.1, hbound.2.trans_eq ?_⟩
  simp only [pow_succ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, factorBoxLower]

theorem dyadic_product_short_lower {r : ℕ} (f : Fin r → ArithmeticFunction ℝ) (box : Fin r → ℕ)
    {m U : ℕ} (hm : (∏ i, dyadicArithmeticFactor (f i) (box i)) m ≠ 0)
    (i : Fin r) (hi : ∀ n, U < n → f i n = 0) : 2 ^ box i ≤ U := by
  classical
  by_contra hle
  have hU : U < 2 ^ box i := lt_of_not_ge hle
  have hfzero : dyadicArithmeticFactor (f i) (box i) = 0 := by
    ext n
    by_cases hmem : n ∈ Finset.Ico (2 ^ box i) (2 ^ (box i + 1))
    · exact (ite_eq_left hmem).trans (hi n (hU.trans_le (Finset.mem_Ico.mp hmem).1))
    · exact ite_eq_right hmem
  have hprodzero : (∏ a : Fin r, dyadicArithmeticFactor (f a) (box a)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hfzero
  rw [hprodzero, ArithmeticFunction.zero_apply] at hm
  exact hm rfl

end

end Erdos287.PairPrimeMoment
