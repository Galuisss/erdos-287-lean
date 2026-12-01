import Erdos287.RootDistributionReduction.CRTLabelMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

theorem retained_root_modEq {k m n z t q : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (d f : Fin n → ℕ)
    (hprod : (∏ l, Nat.lcm (d l) (f l)) = q) (hzt : z ≡ t [MOD q]) :
    (∀ l, Nat.lcm (d l) (f l) ∣ A.primeForm (e (.inr l)) z) ↔
      ∀ l, Nat.lcm (d l) (f l) ∣ A.primeForm (e (.inr l)) t := by
  have hcoord (l : Fin n) : Nat.lcm (d l) (f l) ∣ q :=
    hprod ▸ dvd_prod_of_mem (fun l ↦ Nat.lcm (d l) (f l)) (mem_univ l)
  have hform (l : Fin n) : A.primeForm (e (.inr l)) z ≡ A.primeForm (e (.inr l)) t [MOD q] :=
    (hzt.mul_left (A.primeSlopes (e (.inr l)))).add_right 1
  exact forall_congr' (fun l ↦ (hform l).dvd_iff (hcoord l))

theorem retainedLabelFiber_modEq {k m n z t q : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) (hzt : z ≡ t [MOD q]) :
    retainedLabelFiber A e S z q = retainedLabelFiber A e S t q := by
  classical
  ext p
  rw [mem_retainedLabelFiber, mem_retainedLabelFiber]
  constructor
  · rintro ⟨hd, hf, hroot, hprod⟩
    exact ⟨hd, hf, (retained_root_modEq A e p.1 p.2 hprod hzt).mp hroot, hprod⟩
  · rintro ⟨hd, hf, hroot, hprod⟩
    exact ⟨hd, hf, (retained_root_modEq A e p.1 p.2 hprod hzt).mpr hroot, hprod⟩

theorem retainedLabelCoefficient_modEq {k m n z t q : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (hzt : z ≡ t [MOD q]) :
    retainedLabelCoefficient A e lam z q = retainedLabelCoefficient A e lam t q := by
  unfold retainedLabelCoefficient
  rw [retainedLabelFiber_modEq A e lam.support hzt]

def retainedRootRepresentative {k : ℕ} (A : IntegerTemplate k) (U q a : ℕ)
    (hq : q.Coprime (preSieveModulus U A.modulus)) : ℕ :=
  (Nat.chineseRemainder hq a 0).val

theorem retainedRootRepresentative_spec {k : ℕ} (A : IntegerTemplate k) (U q a : ℕ)
    (hq : q.Coprime (preSieveModulus U A.modulus)) :
    retainedRootRepresentative A U q a hq ≡ a [MOD q] ∧
      retainedRootRepresentative A U q a hq ≡ 0 [MOD preSieveModulus U A.modulus] :=
  (Nat.chineseRemainder hq a 0).property

/-- The true retained λ_dλ_e coefficient of one fixed auxiliary residue.
It is independent of the HB long and short variables. -/
def retainedRootCoefficient {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q a : ℕ)
    (hq : q.Coprime (preSieveModulus U A.modulus)) : ℝ :=
  retainedLabelCoefficient A e lam (retainedRootRepresentative A U q a hq) q

theorem retainedRootCoefficient_abs_le {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q a : ℕ)
    (hq : q.Coprime (preSieveModulus U A.modulus)) (hq0 : q ≠ 0) (hlam : ∀ d, |lam d| ≤ 1) :
    |retainedRootCoefficient A U e lam q a hq| ≤ (q.divisors.card : ℝ) ^ 2 :=
  retainedLabelCoefficient_abs_le A e lam (retainedRootRepresentative_spec A U q a hq).2 hq0 hlam

theorem retainedLabelCoefficient_eq_rootCoefficient {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q a z : ℕ)
    (hq : q.Coprime (preSieveModulus U A.modulus)) (hza : z ≡ a [MOD q]) :
    retainedLabelCoefficient A e lam z q = retainedRootCoefficient A U e lam q a hq :=
  retainedLabelCoefficient_modEq A e lam (hza.trans (retainedRootRepresentative_spec A U q a hq).1.symm)

theorem retainedLabelCoefficient_eq_root_sum {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q z : ℕ)
    (hq : q.Coprime (preSieveModulus U A.modulus)) (hq0 : 0 < q) :
    retainedLabelCoefficient A e lam z q =
      ∑ a ∈ range q, if z ≡ a [MOD q] then retainedRootCoefficient A U e lam q a hq else 0 := by
  classical
  rw [sum_eq_single (z % q)]
  · rw [ite_eq_left (Nat.mod_modEq z q).symm]
    exact retainedLabelCoefficient_eq_rootCoefficient A U e lam q (z % q) z hq (Nat.mod_modEq z q).symm
  · intro a ha hne
    apply ite_eq_right
    intro hza
    have heq : z % q = a := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha)] using hza
    exact hne heq.symm
  · intro hnot
    exact (hnot (mem_range.mpr (Nat.mod_lt z hq0))).elim

theorem retainedRootCoefficient_root {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q a : ℕ)
    (hq : q.Coprime (preSieveModulus U A.modulus)) (hc : retainedRootCoefficient A U e lam q a hq ≠ 0) :
    q ∣ ∏ l, A.primeForm (e (.inr l)) a := by
  obtain ⟨p, hp, hterm⟩ := exists_ne_zero_of_sum_ne_zero hc
  have hpair := (mem_retainedLabelFiber A e lam.support _ q p).mp hp
  have hdiv := prod_dvd_prod_of_dvd (s := univ) (fun l ↦ Nat.lcm (p.1 l) (p.2 l))
    (fun l ↦ A.primeForm (e (.inr l)) (retainedRootRepresentative A U q a hq)) (fun l hl ↦ hpair.2.2.1 l)
  rw [hpair.2.2.2] at hdiv
  have hforms : (∏ l, A.primeForm (e (.inr l)) (retainedRootRepresentative A U q a hq)) ≡
      (∏ l, A.primeForm (e (.inr l)) a) [MOD q] :=
    Nat.ModEq.prod (fun l hl ↦ ((retainedRootRepresentative_spec A U q a hq).1.mul_left
      (A.primeSlopes (e (.inr l)))).add_right 1)
  exact (hforms.dvd_iff (dvd_refl q)).mp hdiv

def retainedAuxiliaryRoots {k m n : ℕ} (A : IntegerTemplate k) (e : (Fin m ⊕ Fin n) ≃ Fin k) (q : ℕ) : Finset ℕ := by
  classical
  exact (range q).filter fun a ↦ q ∣ ∏ l, A.primeForm (e (.inr l)) a

theorem retainedLabelCoefficient_eq_polynomial_root_sum {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q z : ℕ)
    (hq : q.Coprime (preSieveModulus U A.modulus)) (hq0 : 0 < q) :
    retainedLabelCoefficient A e lam z q =
      ∑ a ∈ retainedAuxiliaryRoots A e q, if z ≡ a [MOD q] then retainedRootCoefficient A U e lam q a hq else 0 := by
  classical
  rw [retainedLabelCoefficient_eq_root_sum A U e lam q z hq hq0]
  symm
  apply sum_subset (filter_subset _ _)
  intro a ha hnot
  apply ite_eq_right_iff.mpr
  intro hza
  by_contra hne
  exact hnot (mem_filter.mpr ⟨ha, retainedRootCoefficient_root A U e lam q a hq hne⟩)

end

end Erdos287.PairPrimeMoment
