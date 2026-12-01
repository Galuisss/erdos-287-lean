import Erdos287.RootDistributionReduction.RetainedRootLabels
import Erdos287.RootDistributionReduction.RootParameter

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

theorem rootCRTCompatible_of_root {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (j : Fin k)
    (d f : Fin k → ℕ) (main n : ℕ)
    (hn : n ≡ 0 [MOD preSieveModulus U A.modulus])
    (hroot : ∀ l, Nat.lcm (addSiftingDivisor d j main l) (f l) ∣ A.primeForm l n) :
    rootCRTCompatible A U j d f main :=
  ⟨fun l ↦ Nat.pos_of_dvd_of_pos (hroot l) ((Nat.zero_le n).trans_lt (primeForm_gt_variable A l n)),
    fun l ↦ A.slope_coprime_of_divisor l (hroot l), A.coprimeModuli_of_divisors hn _ hroot⟩

theorem retainedCRTCondition_at_form {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (main z : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    retainedCRTCondition A U e main (A.primeForm (e (.inl 0)) z) p ↔
      z ≡ 0 [MOD preSieveModulus U A.modulus] ∧ main ∣ A.primeForm (e (.inl 1)) z ∧
        ∀ l, Nat.lcm (p.1 l) (p.2 l) ∣ A.primeForm (e (.inr l)) z := by
  constructor
  · rintro ⟨hc, hclass⟩
    have hz := (primeForm_modEq_iff A U (e (.inl 0))
      (addSiftingDivisor (extendDivisor e p.1) (e (.inl 1)) main) (extendDivisor e p.2) z _).mp hclass
    have hroot := (rootCRTResidue_spec A U (e (.inl 1)) (extendDivisor e p.1) (extendDivisor e p.2) main hc z).mpr hz
    have hdiv := (addSiftingDivisor_root_iff A (extendDivisor e p.1) (extendDivisor e p.2) (e (.inl 1)) main z).mp hroot.2
    exact ⟨hroot.1, hdiv.1, (extendDivisor_lcm_root_iff A e p.1 p.2 z).mp hdiv.2⟩
  · rintro ⟨hz, hmain, hret⟩
    have hfull := (extendDivisor_lcm_root_iff A e p.1 p.2 z).mpr hret
    have hroot := (addSiftingDivisor_root_iff A (extendDivisor e p.1) (extendDivisor e p.2) (e (.inl 1)) main z).mpr ⟨hmain, hfull⟩
    have hc := rootCRTCompatible_of_root A U (e (.inl 1)) (extendDivisor e p.1) (extendDivisor e p.2) main z hz hroot
    refine ⟨hc, ?_⟩
    apply (primeForm_modEq_iff A U (e (.inl 0))
      (addSiftingDivisor (extendDivisor e p.1) (e (.inl 1)) main) (extendDivisor e p.2) z _).mpr
    exact (rootCRTResidue_spec A U (e (.inl 1)) (extendDivisor e p.1) (extendDivisor e p.2) main hc z).mp ⟨hz, hroot⟩

theorem mem_retainedCRTLabelFiber {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) (main m aux : ℕ)
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    p ∈ retainedCRTLabelFiber A U e S main m aux ↔
      p.1 ∈ S ∧ p.2 ∈ S ∧ (∏ l, Nat.lcm (p.1 l) (p.2 l)) = aux ∧ retainedCRTCondition A U e main m p := by
  classical
  simp only [retainedCRTLabelFiber, retainedCRTCondition, mem_filter, mem_product, and_assoc]

theorem retainedCRTLabelFiber_at_form {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) (main z aux : ℕ) :
    retainedCRTLabelFiber A U e S main (A.primeForm (e (.inl 0)) z) aux =
      if z ≡ 0 [MOD preSieveModulus U A.modulus] ∧ main ∣ A.primeForm (e (.inl 1)) z then
        retainedLabelFiber A e S z aux else ∅ := by
  classical
  by_cases hbase : z ≡ 0 [MOD preSieveModulus U A.modulus] ∧ main ∣ A.primeForm (e (.inl 1)) z
  · rw [ite_eq_left hbase]
    ext p
    constructor
    · intro hp
      have h := (mem_retainedCRTLabelFiber A U e S main _ aux p).mp hp
      have hroot := (retainedCRTCondition_at_form A U e main z p).mp h.2.2.2
      exact (mem_retainedLabelFiber A e S z aux p).mpr ⟨h.1, h.2.1, hroot.2.2, h.2.2.1⟩
    · intro hp
      have h := (mem_retainedLabelFiber A e S z aux p).mp hp
      exact (mem_retainedCRTLabelFiber A U e S main _ aux p).mpr
        ⟨h.1, h.2.1, h.2.2.2, (retainedCRTCondition_at_form A U e main z p).mpr ⟨hbase.1, hbase.2, h.2.2.1⟩⟩
  · rw [ite_eq_right hbase]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h := (mem_retainedCRTLabelFiber A U e S main _ aux p).mp hp
    have hroot := (retainedCRTCondition_at_form A U e main z p).mp h.2.2.2
    exact hbase ⟨hroot.1, hroot.2.1⟩

theorem retainedCRTLabelCoefficient_at_form {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (main z aux : ℕ) :
    retainedCRTLabelCoefficient A U e lam main (A.primeForm (e (.inl 0)) z) aux =
      if z ≡ 0 [MOD preSieveModulus U A.modulus] ∧ main ∣ A.primeForm (e (.inl 1)) z then
        retainedLabelCoefficient A e lam z aux else 0 := by
  classical
  unfold retainedCRTLabelCoefficient
  rw [retainedCRTLabelFiber_at_form]
  split_ifs
  · rfl
  · exact sum_empty

theorem retainedCRTCondition_prime_parameter {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (main m : ℕ) (hm : 1 ≤ m)
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    retainedCRTCondition A U e main m p ↔
      A.primeForm (e (.inl 0)) (primeClassParameter A (e (.inl 0)) m) = m ∧
        primeClassParameter A (e (.inl 0)) m ≡ 0 [MOD preSieveModulus U A.modulus] ∧
        main ∣ A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m) ∧
        ∀ l, Nat.lcm (p.1 l) (p.2 l) ∣ A.primeForm (e (.inr l)) (primeClassParameter A (e (.inl 0)) m) := by
  constructor
  · intro h
    have hform := (primeClassParameter_reconstruction A U (e (.inl 0))
      (addSiftingDivisor (extendDivisor e p.1) (e (.inl 1)) main) (extendDivisor e p.2) hm h.2).1
    have hroot := primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
      (extendDivisor e p.1) (extendDivisor e p.2) main m hm h.1 h.2
    exact ⟨hform, hroot.1, hroot.2.1, (extendDivisor_lcm_root_iff A e p.1 p.2 _).mp hroot.2.2⟩
  · rintro ⟨hform, hW, hmain, hret⟩
    rw [← hform]
    exact (retainedCRTCondition_at_form A U e main _ p).mpr ⟨hW, hmain, hret⟩

theorem retainedCRTLabelCoefficient_prime_parameter {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (main m aux : ℕ) (hm : 1 ≤ m) :
    retainedCRTLabelCoefficient A U e lam main m aux =
      if A.primeForm (e (.inl 0)) (primeClassParameter A (e (.inl 0)) m) = m ∧
        primeClassParameter A (e (.inl 0)) m ≡ 0 [MOD preSieveModulus U A.modulus] ∧
        main ∣ A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m) then
          retainedLabelCoefficient A e lam (primeClassParameter A (e (.inl 0)) m) aux else 0 := by
  classical
  let z := primeClassParameter A (e (.inl 0)) m
  by_cases hform : A.primeForm (e (.inl 0)) z = m
  · calc
      _ = retainedCRTLabelCoefficient A U e lam main (A.primeForm (e (.inl 0)) z) aux :=
        congrArg (fun m ↦ retainedCRTLabelCoefficient A U e lam main m aux) hform.symm
      _ = _ := by
        rw [retainedCRTLabelCoefficient_at_form]
        simp only [show A.primeForm (e (.inl 0)) (primeClassParameter A (e (.inl 0)) m) = m from hform, true_and]
        rfl
  · have hzcoef : retainedCRTLabelCoefficient A U e lam main m aux = 0 := by
      unfold retainedCRTLabelCoefficient
      apply sum_eq_zero
      intro p hp
      have h := (mem_retainedCRTLabelFiber A U e lam.support main m aux p).mp hp
      have hroot := (retainedCRTCondition_prime_parameter A U e main m hm p).mp h.2.2.2
      exact (hform hroot.1).elim
    rw [hzcoef, ite_eq_right (fun h ↦ hform h.1)]

theorem retainedCRTLabelCoefficient_root_separation {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (main m aux : ℕ) (hm : 1 ≤ m)
    (haux : aux.Coprime (preSieveModulus U A.modulus)) (haux0 : 0 < aux) :
    retainedCRTLabelCoefficient A U e lam main m aux =
      if A.primeForm (e (.inl 0)) (primeClassParameter A (e (.inl 0)) m) = m ∧
        primeClassParameter A (e (.inl 0)) m ≡ 0 [MOD preSieveModulus U A.modulus] ∧
        main ∣ A.primeForm (e (.inl 1)) (primeClassParameter A (e (.inl 0)) m) then
          ∑ a ∈ retainedAuxiliaryRoots A e aux,
            if primeClassParameter A (e (.inl 0)) m ≡ a [MOD aux] then
              retainedRootCoefficient A U e lam aux a haux else 0 else 0 := by
  classical
  rw [retainedCRTLabelCoefficient_prime_parameter A U e lam main m aux hm,
    retainedLabelCoefficient_eq_polynomial_root_sum A U e lam aux _ haux haux0]

end

end Erdos287.PairPrimeMoment
