import Erdos287.RootDistributionReduction.RetainedAuxiliary
import Mathlib.Data.Nat.Squarefree

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

/-- Distinct pre-sieved coordinates recover each divisor from the product. -/
theorem tuple_eq_of_prod_eq_of_cross_coprime {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d f : ι → ℕ}
    (hdf : ∀ i j, i ≠ j → (d i).Coprime (f j))
    (hfd : ∀ i j, i ≠ j → (f i).Coprime (d j))
    (hprod : (∏ i, d i) = ∏ i, f i) : d = f := by
  have hdiv : ∀ (d f : ι → ℕ),
      (∀ i j, i ≠ j → (d i).Coprime (f j)) →
      (∏ i, d i) = (∏ i, f i) → ∀ i, d i ∣ f i := by
    intro d f hcop hp i
    have hc : (d i).Coprime (∏ j ∈ univ.erase i, f j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact hcop i j (ne_of_mem_erase hj).symm
    have hd : d i ∣ ∏ j, f j := hp ▸ dvd_prod_of_mem d (mem_univ i)
    rw [← mul_prod_erase univ f (mem_univ i)] at hd
    exact hc.dvd_mul_right.mp hd
  funext i
  exact Nat.dvd_antisymm (hdiv d f hdf hprod i) (hdiv f d hfd hprod.symm i)

theorem retained_tuple_prod_injective {k m n U z : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (hz : z ≡ 0 [MOD preSieveModulus U A.modulus])
    {d f : Fin n → ℕ}
    (hd : ∀ i, d i ∣ A.primeForm (e (.inr i)) z)
    (hf : ∀ i, f i ∣ A.primeForm (e (.inr i)) z)
    (hprod : (∏ i, d i) = ∏ i, f i) : d = f := by
  have hne : ∀ i j : Fin n, i ≠ j → e (.inr i) ≠ e (.inr j) := by
    intro i j hij he
    exact hij (Sum.inr.inj (e.injective he))
  apply tuple_eq_of_prod_eq_of_cross_coprime (hprod := hprod)
  · intro i j hij
    exact A.coordinate_divisors_coprime hz (hne i j hij) (hd i) (hf j)
  · intro i j hij
    exact A.coordinate_divisors_coprime hz (hne i j hij) (hf i) (hd j)

/-- The original Möbius coefficient has squarefree coordinates. -/
theorem coefficient_squarefree_coords {k : ℕ} {h δ N : ℝ} {d : Fin k → ℕ}
    (hd : coefficient k h δ N d ≠ 0) (i : Fin k) : Squarefree (d i) := by
  have hm := (prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1) i (mem_univ i)
  apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
  exact_mod_cast hm

/-- Actual retained divisor pairs with fixed merged product at one root. -/
def retainedLabelFiber {k m n : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) (z q : ℕ) :
    Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  (S ×ˢ S).filter fun p ↦
    (∀ i, Nat.lcm (p.1 i) (p.2 i) ∣ A.primeForm (e (.inr i)) z) ∧
    (∏ i, Nat.lcm (p.1 i) (p.2 i)) = q

theorem mem_retainedLabelFiber {k m n : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) (z q : ℕ)
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    p ∈ retainedLabelFiber A e S z q ↔
      p.1 ∈ S ∧ p.2 ∈ S ∧
      (∀ i, Nat.lcm (p.1 i) (p.2 i) ∣ A.primeForm (e (.inr i)) z) ∧
      (∏ i, Nat.lcm (p.1 i) (p.2 i)) = q := by
  classical
  simp only [retainedLabelFiber, mem_filter, mem_product, and_assoc]

/-- Only two ordinary divisors of q encode the complete retained tuple pair. -/
theorem retainedLabelFiber_card_le {k m n U z q : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ))
    (hz : z ≡ 0 [MOD preSieveModulus U A.modulus]) (hq : q ≠ 0) :
    (retainedLabelFiber A e S z q).card ≤ q.divisors.card ^ 2 := by
  classical
  have hroot (p) (hp : p ∈ retainedLabelFiber A e S z q) :
      (∀ i, p.1 i ∣ A.primeForm (e (.inr i)) z) ∧
      (∀ i, p.2 i ∣ A.primeForm (e (.inr i)) z) := by
    have h := (mem_retainedLabelFiber A e S z q p).mp hp
    exact ⟨fun i ↦ (Nat.dvd_lcm_left _ _).trans (h.2.2.1 i),
      fun i ↦ (Nat.dvd_lcm_right _ _).trans (h.2.2.1 i)⟩
  have hcard : (retainedLabelFiber A e S z q).card ≤ (q.divisors ×ˢ q.divisors).card := by
    apply card_le_card_of_injOn (fun p ↦ (∏ i, p.1 i, ∏ i, p.2 i))
    · intro p hp
      have h := (mem_retainedLabelFiber A e S z q p).mp hp
      apply mem_product.mpr
      constructor
      · apply Nat.mem_divisors.mpr
        refine ⟨?_, hq⟩
        rw [← h.2.2.2]
        exact prod_dvd_prod_of_dvd _ _ (fun i _ ↦ Nat.dvd_lcm_left _ _)
      · apply Nat.mem_divisors.mpr
        refine ⟨?_, hq⟩
        rw [← h.2.2.2]
        exact prod_dvd_prod_of_dvd _ _ (fun i _ ↦ Nat.dvd_lcm_right _ _)
    · intro p hp t ht he
      apply Prod.ext
      · exact retained_tuple_prod_injective A e hz (hroot p hp).1 (hroot t ht).1 (congrArg Prod.fst he)
      · exact retained_tuple_prod_injective A e hz (hroot p hp).2 (hroot t ht).2 (congrArg Prod.snd he)
  simpa only [card_product, pow_two] using hcard

theorem retainedLabelFiber_abs_mass_le {k m n U z q : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ)
    (hz : z ≡ 0 [MOD preSieveModulus U A.modulus]) (hq : q ≠ 0)
    (hlam : ∀ d, |lam d| ≤ 1) :
    ∑ p ∈ retainedLabelFiber A e lam.support z q, |lam p.1 * lam p.2| ≤
      (q.divisors.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _p ∈ retainedLabelFiber A e lam.support z q, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hlam p.1) (abs_nonneg _)).trans (by simpa using hlam p.2)
    _ = (retainedLabelFiber A e lam.support z q).card := by simp
    _ ≤ (q.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast retainedLabelFiber_card_le A e lam.support hz hq

private theorem squarefree_lcm_aux {r s : ℕ} (hr : Squarefree r) (hs : Squarefree s) :
    Squarefree (Nat.lcm r s) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hr.ne_zero hs.ne_zero)
  intro p
  rw [Nat.factorization_lcm hr.ne_zero hs.ne_zero]
  exact max_le (hr.natFactorization_le_one p) (hs.natFactorization_le_one p)

theorem retained_merged_product_squarefree {k m n U z : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (hz : z ≡ 0 [MOD preSieveModulus U A.modulus]) (d f : Fin n → ℕ)
    (hd : ∀ i, Squarefree (d i)) (hf : ∀ i, Squarefree (f i))
    (hroot : ∀ i, Nat.lcm (d i) (f i) ∣ A.primeForm (e (.inr i)) z) :
    Squarefree (∏ i, Nat.lcm (d i) (f i)) := by
  apply squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hij
    change IsRelPrime (Nat.lcm (d i) (f i)) (Nat.lcm (d j) (f j))
    rw [← Nat.coprime_iff_isRelPrime]
    apply A.coordinate_divisors_coprime hz _ (hroot i) (hroot j)
    intro he
    exact hij (Sum.inr.inj (e.injective he))
  · intro i hi
    exact squarefree_lcm_aux (hd i) (hf i)

def retainedLabelCoefficient {k m n : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (z q : ℕ) : ℝ :=
  ∑ p ∈ retainedLabelFiber A e lam.support z q, lam p.1 * lam p.2

theorem retainedLabelCoefficient_abs_le {k m n U z q : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ)
    (hz : z ≡ 0 [MOD preSieveModulus U A.modulus]) (hq : q ≠ 0)
    (hlam : ∀ d, |lam d| ≤ 1) :
    |retainedLabelCoefficient A e lam z q| ≤ (q.divisors.card : ℝ) ^ 2 :=
  (abs_sum_le_sum_abs _ _).trans (retainedLabelFiber_abs_mass_le A e lam hz hq hlam)

theorem retainedLabelCoefficient_squarefree {k m n U z q : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ)
    (hz : z ≡ 0 [MOD preSieveModulus U A.modulus])
    (hsq : ∀ d ∈ lam.support, ∀ i, Squarefree (d i))
    (hq : retainedLabelCoefficient A e lam z q ≠ 0) : Squarefree q := by
  obtain ⟨p, hp, hterm⟩ := exists_ne_zero_of_sum_ne_zero hq
  have h := (mem_retainedLabelFiber A e lam.support z q p).mp hp
  rw [← h.2.2.2]
  exact retained_merged_product_squarefree A e hz p.1 p.2 (hsq p.1 h.1) (hsq p.2 h.2.1) h.2.2.1

def retainedLabelCarrier {n : ℕ} (S : Finset (Fin n → ℕ)) : Finset ℕ :=
  (S ×ˢ S).image fun p ↦ ∏ i, Nat.lcm (p.1 i) (p.2 i)

theorem sum_label_fibers {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (label : α → ℕ) (a : α → ℝ) (H : ℕ → ℝ) :
    (∑ q ∈ S.image label, (∑ p ∈ S.filter (fun p ↦ P p ∧ label p = q), a p) * H q) =
      ∑ p ∈ S, if P p then a p * H (label p) else 0 := by
  classical
  have hfiber : ∀ q, (S.filter P).filter (fun p ↦ label p = q) =
      S.filter (fun p ↦ P p ∧ label p = q) := by
    intro q
    ext p
    simp only [mem_filter, and_assoc]
  calc
    _ = ∑ q ∈ S.image label, ∑ p ∈ (S.filter P).filter (fun p ↦ label p = q),
        a p * H (label p) := by
      apply sum_congr rfl
      intro q hq
      rw [hfiber q, sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2.2]
    _ = ∑ p ∈ S.filter P, a p * H (label p) :=
      sum_fiberwise_of_maps_to (fun p hp ↦ mem_image_of_mem label (mem_filter.mp hp).1) _
    _ = _ := sum_filter _ _

theorem retainedLabelCoefficient_sum {k m n : ℕ} (A : IntegerTemplate k)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (z : ℕ) (H : ℕ → ℝ) :
    (∑ q ∈ retainedLabelCarrier lam.support, retainedLabelCoefficient A e lam z q * H q) =
      ∑ d ∈ lam.support, ∑ f ∈ lam.support,
        if (∀ i, Nat.lcm (d i) (f i) ∣ A.primeForm (e (.inr i)) z) then
          lam d * lam f * H (∏ i, Nat.lcm (d i) (f i)) else 0 := by
  classical
  simpa only [retainedLabelCarrier, retainedLabelCoefficient, retainedLabelFiber, sum_product] using
    sum_label_fibers (lam.support ×ˢ lam.support)
      (fun p ↦ ∀ i, Nat.lcm (p.1 i) (p.2 i) ∣ A.primeForm (e (.inr i)) z)
      (fun p ↦ ∏ i, Nat.lcm (p.1 i) (p.2 i)) (fun p ↦ lam p.1 * lam p.2) H

attribute [local irreducible] sieveDimension M26

theorem sieveMarkedCoefficients_squarefree {m n : ℕ}
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N)
    {d : Fin n → ℕ} (hd : d ∈ (sieveMarkedCoefficients e N hN).support) (i : Fin n) :
    Squarefree (d i) := by
  have hne : coefficient sieveDimension sieveKernelH sieveDelta N (extendDivisor e d) ≠ 0 :=
    Finsupp.mem_support_iff.mp hd
  simpa only [extendDivisor_retained] using coefficient_squarefree_coords hne (e (.inr i))

theorem actual_retainedLabelFiber_abs_mass_le {m n U z q : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N)
    (hz : z ≡ 0 [MOD preSieveModulus U A.modulus]) (hq : q ≠ 0) :
    ∑ p ∈ retainedLabelFiber A e (sieveMarkedCoefficients e N hN).support z q,
      |sieveMarkedCoefficients e N hN p.1 * sieveMarkedCoefficients e N hN p.2| ≤
      (q.divisors.card : ℝ) ^ 2 :=
  retainedLabelFiber_abs_mass_le A e _ hz hq (abs_sieveMarkedCoefficients_le_one e N hN)

end

end Erdos287.PairPrimeMoment
