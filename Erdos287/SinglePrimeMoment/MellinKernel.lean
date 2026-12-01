import Erdos287.SinglePrimeMoment.Finite
import Erdos287.SinglePrimeMoment.DecorationMajorant

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve ZeroMomentMellin

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The complete marked divisor kernel, with the actual totient CRT denominator. -/
def primeDirichletTerm {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) (N : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ)) (s t : Fin k → ℝ) : ℂ :=
  if x.1 i = 1 ∧ x.2 i = 1 then
    (primePairDensity A U x.1 x.2 : ℂ) * divisorMellinFactor N x.1 s * divisorMellinFactor N x.2 t else 0

theorem primeDirichletTerm_nonzero_squarefree {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (N : ℝ) {x : (Fin k → ℕ) × (Fin k → ℕ)} {s t : Fin k → ℝ}
    (hx : primeDirichletTerm A U i N x s t ≠ 0) :
    (∀ j, Squarefree (x.1 j)) ∧ (∀ j, Squarefree (x.2 j)) := by
  unfold primeDirichletTerm at hx
  split_ifs at hx with hi
  · have hprod := mul_ne_zero_iff.mp hx
    have hd : divisorMellinFactor N x.1 s ≠ 0 := (mul_ne_zero_iff.mp hprod.1).2
    have he : divisorMellinFactor N x.2 t ≠ 0 := hprod.2
    constructor
    · intro j
      have hfactor := (Finset.prod_ne_zero_iff.mp hd) j (Finset.mem_univ j)
      have hmu : ArithmeticFunction.moebius (x.1 j) ≠ 0 := by
        intro h
        exact (mul_ne_zero_iff.mp hfactor).1 (by simp [h])
      exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
    · intro j
      have hfactor := (Finset.prod_ne_zero_iff.mp he) j (Finset.mem_univ j)
      have hmu : ArithmeticFunction.moebius (x.2 j) ≠ 0 := by
        intro h
        exact (mul_ne_zero_iff.mp hfactor).1 (by simp [h])
      exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
  · exact (hx rfl).elim

theorem primeDirichletTerm_nonzero_coprime {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (N : ℝ) {x : (Fin k → ℕ) × (Fin k → ℕ)} {s t : Fin k → ℝ}
    (hx : primeDirichletTerm A U i N x s t ≠ 0) :
    CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (x.1 j) (x.2 j)) := by
  unfold primeDirichletTerm primePairDensity at hx
  split_ifs at hx with hi hc
  · exact hc.1
  · simp at hx
  · exact (hx rfl).elim

theorem primeDirichletTerm_nonzero_range {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (N : ℝ) {x : (Fin k → ℕ) × (Fin k → ℕ)} {s t : Fin k → ℝ}
    (hx : primeDirichletTerm A U i N x s t ≠ 0) :
    x ∈ Set.range (assemble (k := k) (W := preSieveModulus U A.modulus)) :=
  ⟨decode (preSieveModulus U A.modulus) x, assemble_decode x
    (primeDirichletTerm_nonzero_squarefree A U i N hx) (primeDirichletTerm_nonzero_coprime A U i N hx)⟩

def stateAllowed {k : ℕ} (i : Fin k) : PrimeState k → Prop
  | .absent => True
  | .left j => j ≠ i
  | .right j => j ≠ i
  | .both j => j ≠ i

def primeStateWeight {k : ℕ} (N : ℝ) (i : Fin k) (p : ℕ) (v : PrimeState k)
    (s t : Fin k → ℝ) : ℂ :=
  match v with
  | .absent => 1
  | _ => if stateAllowed i v then stateNumerator N p v s t / ((p : ℂ) - 1) else 0

theorem assemble_marked_iff {k W : ℕ} (a : PrimeDecoration k W) (i : Fin k) :
    ((assemble a).1 i = 1 ∧ (assemble a).2 i = 1) ↔ ∀ p ∈ a.support, stateAllowed i (a p) := by
  constructor
  · intro hi p _
    cases hs : a p with
    | absent => trivial
    | left j =>
      intro hji
      subst j
      have hp := (prime_dvd_assemble_left a p i).mpr (Or.inl hs)
      rw [hi.1] at hp
      exact p.property.1.not_dvd_one hp
    | right j =>
      intro hji
      subst j
      have hp := (prime_dvd_assemble_right a p i).mpr (Or.inl hs)
      rw [hi.2] at hp
      exact p.property.1.not_dvd_one hp
    | both j =>
      intro hji
      subst j
      have hp := (prime_dvd_assemble_left a p i).mpr (Or.inr hs)
      rw [hi.1] at hp
      exact p.property.1.not_dvd_one hp
  · intro hi
    have hl : leftPrimes a i = ∅ := by
      unfold leftPrimes
      apply Finset.filter_eq_empty_iff.mpr
      intro p hps hpi
      have ht := hi p hps
      rcases hpi with h | h <;> simp [h, stateAllowed] at ht
    have hr : rightPrimes a i = ∅ := by
      unfold rightPrimes
      apply Finset.filter_eq_empty_iff.mpr
      intro p hps hpi
      have ht := hi p hps
      rcases hpi with h | h <;> simp [h, stateAllowed] at ht
    simp [assemble, hl, hr]

theorem assemble_totient_product {k W : ℕ} (a : PrimeDecoration k W) :
    (∏ j, (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient) =
      ∏ p ∈ a.support, ((p : ℕ) - 1) := by
  have hq : Set.Pairwise ((Finset.univ : Finset (Fin k)) : Set (Fin k))
      (fun j l ↦ (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).Coprime
        (Nat.lcm ((assemble a).1 l) ((assemble a).2 l))) := by
    intro j _ l _ hjl
    exact assemble_coprimeModuli a (fun h ↦ hjl (Fin.succ_inj.mp h))
  have hp : Set.Pairwise (a.support : Set (OutsidePrime W)) (fun p q ↦ (p : ℕ).Coprime q) := by
    intro p _ q _ hpq
    exact (Nat.coprime_primes p.property.1 q.property.1).mpr (fun h ↦ hpq (Subtype.ext h))
  have hφq : Nat.totient (∏ j, Nat.lcm ((assemble a).1 j) ((assemble a).2 j)) =
      ∏ j, (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient :=
    ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_totient _ hq
  have hφp : Nat.totient (∏ p ∈ a.support, (p : ℕ)) = ∏ p ∈ a.support, (p : ℕ).totient :=
    ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_totient _ hp
  rw [← hφq, assemble_modulus_product, hφp]
  exact Finset.prod_congr rfl (fun p _ ↦ Nat.totient_prime p.property.1)

theorem primeDirichletTerm_assemble_product {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (N : ℝ) (a : PrimeDecoration k (preSieveModulus U A.modulus)) (s t : Fin k → ℝ) :
    primeDirichletTerm A U i N (assemble a) s t =
      ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
        decorationProduct (fun (p : OutsidePrime (preSieveModulus U A.modulus)) v ↦ primeStateWeight N i p v s t) a := by
  have hc := And.intro (assemble_coprimeModuli a) (assemble_slopes_coprime A U a)
  unfold primeDirichletTerm
  by_cases hi : (assemble a).1 i = 1 ∧ (assemble a).2 i = 1
  · rw [ite_eq_left hi]
    unfold primePairDensity
    rw [ite_eq_left hc]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [one_div, Nat.cast_mul, mul_inv_rev]
    rw [show ((∏ j, (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient : ℕ) : ℂ)⁻¹ *
        ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ * divisorMellinFactor N (assemble a).1 s *
          divisorMellinFactor N (assemble a).2 t =
        ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
          (divisorMellinFactor N (assemble a).1 s * divisorMellinFactor N (assemble a).2 t /
            ((∏ j, (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient : ℕ) : ℂ)) by ring]
    congr 1
    rw [divisorMellinFactor_assemble_product, assemble_totient_product]
    unfold decorationProduct
    rw [Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hallow := (assemble_marked_iff a i).mp hi p hp
    have hne : a p ≠ PrimeState.absent := Finsupp.mem_support_iff.mp hp
    cases hv : a p <;> simp_all [primeStateWeight, stateAllowed, div_eq_mul_inv, Nat.cast_sub p.property.1.one_le]
  · rw [ite_eq_right hi]
    have hbad : ∃ p ∈ a.support, ¬stateAllowed i (a p) := by
      simpa only [not_forall, exists_prop] using mt (assemble_marked_iff a i).mpr hi
    obtain ⟨p, hp, hpi⟩ := hbad
    have hz : primeStateWeight N i p (a p) s t = 0 := by
      cases hv : a p <;> simp_all [primeStateWeight, stateAllowed]
    rw [decorationProduct, Finset.prod_eq_zero hp hz, mul_zero]

end

end Erdos287.SinglePrimeMoment
