import Erdos287.RootDistributionReduction.TypeIILabels

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

/-- The exact retained coefficient pairs in one prime-variable CRT class,
with a fixed actual merged divisor label. -/
def retainedCRTLabelFiber {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) (main m aux : ℕ) :
    Finset ((Fin n → ℕ) × (Fin n → ℕ)) := by
  classical
  exact (S ×ˢ S).filter fun p ↦
    (∏ l, Nat.lcm (p.1 l) (p.2 l)) = aux ∧
    rootCRTCompatible A U (e (.inl 1)) (extendDivisor e p.1) (extendDivisor e p.2) main ∧
    m ≡ A.primeForm (e (.inl 0)) (rootCRTResidue A U (e (.inl 1))
      (extendDivisor e p.1) (extendDivisor e p.2) main)
      [MOD primeModulus A U (e (.inl 0))
        (addSiftingDivisor (extendDivisor e p.1) (e (.inl 1)) main) (extendDivisor e p.2)]

theorem retainedCRTLabelFiber_root {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) {main m aux : ℕ} (hm : 1 ≤ m)
    {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ retainedCRTLabelFiber A U e S main m aux) :
    primeClassParameter A (e (.inl 0)) m ≡ 0 [MOD preSieveModulus U A.modulus] ∧
      p ∈ retainedLabelFiber A e S (primeClassParameter A (e (.inl 0)) m) aux := by
  classical
  have h := mem_filter.mp hp
  have hroot := primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
    (extendDivisor e p.1) (extendDivisor e p.2) main m hm h.2.2.1 h.2.2.2
  refine ⟨hroot.1, (mem_retainedLabelFiber A e S _ aux p).mpr ?_⟩
  have hS := mem_product.mp h.1
  exact ⟨hS.1, hS.2, (extendDivisor_lcm_root_iff A e p.1 p.2 _).mp hroot.2.2, h.2.1⟩

theorem retainedLabelFiber_label_pos {k m n z q : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ))
    {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ retainedLabelFiber A e S z q) : 0 < q := by
  have h := (mem_retainedLabelFiber A e S z q p).mp hp
  rw [← h.2.2.2]
  apply prod_pos
  intro l hl
  have hform : 0 < A.primeForm (e (.inr l)) z :=
    (Nat.zero_le z).trans_lt (primeForm_gt_variable A (e (.inr l)) z)
  by_contra hn
  have hzero := Nat.eq_zero_of_not_pos hn
  have hd := h.2.2.1 l
  rw [hzero, zero_dvd_iff] at hd
  exact hform.ne' hd

/-- This bound retains the complete original CRT predicate, including its
compatibility condition and the true residue class. -/
theorem retainedCRTLabelFiber_abs_mass_le {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (main m aux : ℕ)
    (hm : 1 ≤ m) (hlam : ∀ d, |lam d| ≤ 1) :
    ∑ p ∈ retainedCRTLabelFiber A U e lam.support main m aux, |lam p.1 * lam p.2| ≤
      (aux.divisors.card : ℝ) ^ 2 := by
  classical
  by_cases hnon : (retainedCRTLabelFiber A U e lam.support main m aux).Nonempty
  · obtain ⟨p, hp⟩ := hnon
    have hroot := retainedCRTLabelFiber_root A U e lam.support hm hp
    have hpos := retainedLabelFiber_label_pos A e lam.support hroot.2
    have hsub : retainedCRTLabelFiber A U e lam.support main m aux ⊆
        retainedLabelFiber A e lam.support (primeClassParameter A (e (.inl 0)) m) aux :=
      fun t ht ↦ (retainedCRTLabelFiber_root A U e lam.support hm ht).2
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun t ht hnot ↦ abs_nonneg _)).trans
      (retainedLabelFiber_abs_mass_le A e lam hroot.1 hpos.ne' hlam)
  · rw [not_nonempty_iff_eq_empty.mp hnon, sum_empty]
    positivity

def retainedCRTLabelCoefficient {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (main m aux : ℕ) : ℝ :=
  ∑ p ∈ retainedCRTLabelFiber A U e lam.support main m aux, lam p.1 * lam p.2

theorem retainedCRTLabelCoefficient_abs_le {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (main m aux : ℕ)
    (hm : 1 ≤ m) (hlam : ∀ d, |lam d| ≤ 1) :
    |retainedCRTLabelCoefficient A U e lam main m aux| ≤ (aux.divisors.card : ℝ) ^ 2 :=
  (abs_sum_le_sum_abs _ _).trans (retainedCRTLabelFiber_abs_mass_le A U e lam main m aux hm hlam)

def retainedCRTCondition {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (main m : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) : Prop :=
  rootCRTCompatible A U (e (.inl 1)) (extendDivisor e p.1) (extendDivisor e p.2) main ∧
    m ≡ A.primeForm (e (.inl 0)) (rootCRTResidue A U (e (.inl 1))
      (extendDivisor e p.1) (extendDivisor e p.2) main)
      [MOD primeModulus A U (e (.inl 0))
        (addSiftingDivisor (extendDivisor e p.1) (e (.inl 1)) main) (extendDivisor e p.2)]

theorem retainedCRTLabelCoefficient_sum {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (main m : ℕ) (H : ℕ → ℝ) :
    (∑ aux ∈ retainedLabelCarrier lam.support, retainedCRTLabelCoefficient A U e lam main m aux * H aux) =
      ∑ d ∈ lam.support, ∑ f ∈ lam.support,
        if retainedCRTCondition A U e main m (d, f) then
          lam d * lam f * H (∏ l, Nat.lcm (d l) (f l)) else 0 := by
  classical
  have hfiber : ∀ aux, retainedCRTLabelFiber A U e lam.support main m aux =
      (lam.support ×ˢ lam.support).filter (fun p ↦ retainedCRTCondition A U e main m p ∧
        (∏ l, Nat.lcm (p.1 l) (p.2 l)) = aux) := by
    intro aux
    ext p
    simp only [retainedCRTLabelFiber, mem_filter]
    change (p ∈ lam.support ×ˢ lam.support ∧
      ((∏ l, Nat.lcm (p.1 l) (p.2 l)) = aux ∧ retainedCRTCondition A U e main m p)) ↔
      (p ∈ lam.support ×ˢ lam.support ∧
        (retainedCRTCondition A U e main m p ∧ (∏ l, Nat.lcm (p.1 l) (p.2 l)) = aux))
    exact and_congr_right (fun _ ↦ and_comm)
  simp_rw [retainedCRTLabelCoefficient, hfiber]
  simpa only [retainedLabelCarrier, sum_product] using
    sum_label_fibers (lam.support ×ˢ lam.support) (retainedCRTCondition A U e main m)
      (fun p ↦ ∏ l, Nat.lcm (p.1 l) (p.2 l)) (fun p ↦ lam p.1 * lam p.2) H

attribute [local irreducible] sieveDimension M26

theorem actual_retainedCRTLabelCoefficient_abs_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (main m aux : ℕ) (hm : 1 ≤ m) :
    |retainedCRTLabelCoefficient A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) main m aux| ≤
      (aux.divisors.card : ℝ) ^ 2 :=
  retainedCRTLabelCoefficient_abs_le A _ e _ main m aux hm (abs_sieveMarkedCoefficients_le_one e N hN)

end

end Erdos287.PairPrimeMoment
