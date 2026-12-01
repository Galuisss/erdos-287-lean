import Erdos287.SinglePrimeMoment.MarkedCoefficients

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory Filter BFMCoefficients ZeroMomentMellin MaynardSieve EulerFactors

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def retainedPairDensity {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (d f : Fin n → ℕ) : ℝ :=
  if CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (d j) (f j)) ∧
      ∀ j, (A.primeSlopes (e (.inr j))).Coprime (Nat.lcm (d j) (f j))
    then 1 / ((preSieveModulus U A.modulus).totient * ∏ j, (Nat.lcm (d j) (f j)).totient : ℕ) else 0

def retainedDirichletTerm {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ) (e : (Fin m ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (x : (Fin n → ℕ) × (Fin n → ℕ)) (s t : Fin n → ℝ) : ℂ :=
  (retainedPairDensity A U e x.1 x.2 : ℂ) * divisorMellinFactor N x.1 s * divisorMellinFactor N x.2 t

theorem retainedDirichletTerm_eq {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (N : ℝ) (x : (Fin n → ℕ) × (Fin n → ℕ)) (s t : Fin n → ℝ) :
    retainedDirichletTerm A U e N x s t =
      if CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (x.1 j) (x.2 j)) ∧
          ∀ j, (A.primeSlopes (e (.inr j))).Coprime (Nat.lcm (x.1 j) (x.2 j)) then
        ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
          ∏ j, coordinateTotientTerm N (x.1 j) (x.2 j) (s j) (t j) else 0 := by
  unfold retainedDirichletTerm retainedPairDensity
  split_ifs
  · simp only [divisorMellinFactor, coordinateTotientTerm, oneDivisorFactor,
      Finset.prod_mul_distrib, Nat.cast_mul, Nat.cast_prod, div_eq_mul_inv, mul_inv_rev]
    push_cast
    simp only [Finset.prod_inv_distrib]
    ring
  · simp

theorem retainedDirichletTerm_norm_le {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {N : ℝ} (hN : 1 < N)
    (x : (Fin n → ℕ) × (Fin n → ℕ)) (s t : Fin n → ℝ) :
    ‖retainedDirichletTerm A U e N x s t‖ ≤
      ((preSieveModulus U A.modulus).totient : ℝ)⁻¹ * tupleTotientMajorant n (Real.log N)⁻¹ x := by
  rw [retainedDirichletTerm_eq]
  split_ifs
  · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ coordinateTotientTerm_norm_le hN _ _ _ _)) (by positivity)
  · simp only [norm_zero]
    exact mul_nonneg (by positivity) (tupleTotientMajorant_nonneg _ _ _)

theorem retainedDirichletTerm_nonzero_squarefree {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (N : ℝ) {x : (Fin n → ℕ) × (Fin n → ℕ)} {s t : Fin n → ℝ}
    (hx : retainedDirichletTerm A U e N x s t ≠ 0) :
    (∀ j, Squarefree (x.1 j)) ∧ (∀ j, Squarefree (x.2 j)) := by
  have hp := mul_ne_zero_iff.mp hx
  have hd := (mul_ne_zero_iff.mp hp.1).2
  have hf := hp.2
  constructor
  · intro j
    have ht := (Finset.prod_ne_zero_iff.mp hd) j (Finset.mem_univ j)
    apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    intro h
    exact (mul_ne_zero_iff.mp ht).1 (by simp [h])
  · intro j
    have ht := (Finset.prod_ne_zero_iff.mp hf) j (Finset.mem_univ j)
    apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    intro h
    exact (mul_ne_zero_iff.mp ht).1 (by simp [h])

theorem retainedDirichletTerm_nonzero_range {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (N : ℝ) {x : (Fin n → ℕ) × (Fin n → ℕ)} {s t : Fin n → ℝ}
    (hx : retainedDirichletTerm A U e N x s t ≠ 0) :
    x ∈ Set.range (assemble (k := n) (W := preSieveModulus U A.modulus)) := by
  have hpc : CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (x.1 j) (x.2 j)) := by
    rw [retainedDirichletTerm_eq] at hx
    split_ifs at hx with hc
    · exact hc.1
    · exact (hx rfl).elim
  exact ⟨decode (preSieveModulus U A.modulus) x,
    assemble_decode x (retainedDirichletTerm_nonzero_squarefree A U e N hx) hpc⟩

theorem retained_assemble_slopes_coprime {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (a : PrimeDecoration n (preSieveModulus U A.modulus)) (j : Fin n) :
    (A.primeSlopes (e (.inr j))).Coprime (Nat.lcm ((assemble a).1 j) ((assemble a).2 j)) := by
  apply Nat.coprime_of_dvd'
  intro p hp hps hpq
  have hpW := slope_prime_dvd_preSieve A U (e (.inr j)) hp hps
  have hj0 : (0 : Fin (n + 1)) ≠ j.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_succ] at hv
    omega
  have hc := assemble_coprimeModuli a hj0
  exact hc.gcd_eq_one ▸ Nat.dvd_gcd hpW hpq

theorem retainedDirichletTerm_assemble_product {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (N : ℝ)
    (a : PrimeDecoration n (preSieveModulus U A.modulus)) (s t : Fin n → ℝ) :
    retainedDirichletTerm A U e N (assemble a) s t = ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
      decorationProduct (fun (p : OutsidePrime (preSieveModulus U A.modulus)) v ↦ totientStateWeight N p v s t) a := by
  rw [retainedDirichletTerm_eq, ite_eq_left ⟨assemble_coprimeModuli a, retained_assemble_slopes_coprime A U e a⟩,
    totientStateWeight_assemble_product]

theorem retainedDirichletTerm_tsum_eulerProduct {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {N : ℝ} (hN : 1 < N) (s t : Fin n → ℝ) :
    (∑' x, retainedDirichletTerm A U e N x s t) = ((preSieveModulus U A.modulus).totient : ℂ)⁻¹ *
      ∏' p : OutsidePrime (preSieveModulus U A.modulus), primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) := by
  have ht : (∑' a : PrimeDecoration n (preSieveModulus U A.modulus), retainedDirichletTerm A U e N (assemble a) s t) =
      ∑' x, retainedDirichletTerm A U e N x s t := by
    apply (assemble_injective (k := n) (W := preSieveModulus U A.modulus)).tsum_eq
      (f := fun x ↦ retainedDirichletTerm A U e N x s t)
    intro x hx
    exact retainedDirichletTerm_nonzero_range A U e N hx
  rw [← ht]
  simp_rw [retainedDirichletTerm_assemble_product]
  rw [tsum_mul_left]
  congr 1
  exact (totientEuler_hasProd hN s t).tprod_eq.symm

end

end Erdos287.SinglePrimeMoment
