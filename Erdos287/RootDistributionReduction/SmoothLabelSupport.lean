import Erdos287.RootDistributionReduction.CanonicalSmoothRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

attribute [local irreducible] sieveDimension M26

theorem actual_rootColumnCoefficient_aux_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v)
    (hc : rootColumnCoefficient A U e (sieveMarkedCoefficients e N hN) f short u v aux r ≠ 0) : Squarefree aux := by
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A U e _ f short u v aux r hc).1
  have hh := (mem_retainedCRTLabelFiber A U e _ (r * short) (u * v) aux p).mp hp
  have hroot := primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
    (extendDivisor e p.1) (extendDivisor e p.2) (r * short) (u * v) hm hh.2.2.2.1 hh.2.2.2.2
  rw [← hh.2.2.1]
  exact retained_merged_product_squarefree A e hroot.1 p.1 p.2
    (sieveMarkedCoefficients_squarefree e hN hh.1) (sieveMarkedCoefficients_squarefree e hN hh.2.1)
    ((extendDivisor_lcm_root_iff A e p.1 p.2 _).mp hroot.2.2)

def actualPoissonLabelGood {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (short aux r : ℕ) : Prop :=
  Squarefree aux ∧ aux.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) ∧
    (aux : ℝ) ≤ N ^ (2 * sieveDelta) ∧ 0 < r * short ∧
    (r * short).Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) ∧
    (A.primeSlopes (e (.inl 1))).Coprime (r * short)

theorem actual_rootColumnCoefficient_label_good {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v)
    (hc : rootColumnCoefficient A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) f short u v aux r ≠ 0) :
    actualPoissonLabelGood A e N short aux r := by
  have hd := rootColumnCoefficient_canonical_data A (preSieveCutoff sieveDimension) e _ f short u v aux r hm hc
  exact ⟨actual_rootColumnCoefficient_aux_squarefree A _ e hN f short u v aux r hm hc, hd.2.2.1,
    actual_rootColumnCoefficient_aux_bound A e hN f short u v aux r hc, hd.2.1, hd.2.2.2.1, hd.2.2.2.2⟩

theorem actual_smoothedRootColumnPair_label_good {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (short v₁ v₂ aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hc : smoothedRootColumnPair A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN)
      f short v₁ v₂ aux₁ r₁ aux₂ r₂ M ≠ 0) :
    actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ := by
  classical
  obtain ⟨u, hu, hterm⟩ := exists_ne_zero_of_sum_ne_zero hc
  have hfac := mul_ne_zero_iff.mp hterm
  have hpair := mul_ne_zero_iff.mp hfac.2
  have hcol₂ : rootColumnCoefficient A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN)
      f short u v₂ aux₂ r₂ ≠ 0 := fun hh ↦ hpair.2 (by rw [hh, star_zero])
  have hu0 : 0 < u := by
    by_contra hu0
    have hz : u = 0 := Nat.eq_zero_of_not_pos hu0
    apply hfac.1
    rw [hz, Nat.cast_zero, zero_div, DICutoff.schwartzPhi_apply,
      DICutoff.phi_eq_zero_left (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.ofReal_zero]
  exact ⟨actual_rootColumnCoefficient_label_good A e hN f short u v₁ aux₁ r₁ (Nat.mul_pos hu0 hv₁) hpair.1,
    actual_rootColumnCoefficient_label_good A e hN f short u v₂ aux₂ r₂ (Nat.mul_pos hu0 hv₂) hcol₂⟩

end

end Erdos287.PairPrimeMoment
