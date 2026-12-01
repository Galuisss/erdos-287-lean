import Erdos287.RootDistributionReduction.CanonicalRootClasses

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions

theorem finite_gate_separation {α : Type*} (S : Finset α) (B : Prop) [Decidable B]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (c : α → ℝ)
    (hQ : ∀ a ∈ S, Q a ↔ B ∧ P a) :
    (if B then ∑ a ∈ S, if P a then c a else 0 else 0) =
      ∑ a ∈ S, if Q a then c a else 0 := by
  classical
  by_cases hB : B
  · rw [ite_eq_left hB]
    apply sum_congr rfl
    intro a ha
    by_cases hP : P a
    · rw [ite_eq_left hP, ite_eq_left ((hQ a ha).mpr ⟨hB, hP⟩)]
    · rw [ite_eq_right hP, ite_eq_right (fun h ↦ hP ((hQ a ha).mp h).2)]
  · rw [ite_eq_right hB]
    symm
    apply sum_eq_zero
    intro a ha
    exact ite_eq_right (fun h ↦ hB ((hQ a ha).mp h).1)

theorem retainedCRTLabelCoefficient_canonical {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux main m : ℕ) [NeZero main]
    (hm : 1 ≤ m) (haux : aux.Coprime (preSieveModulus U A.modulus)) (haux0 : 0 < aux)
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime main) :
    retainedCRTLabelCoefficient A U e lam main m aux =
      ∑ a ∈ retainedAuxiliaryRoots A e aux,
        if m ≡ canonicalPrimeResidue A U e aux main a haux hmain
          [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main)] then
          retainedRootCoefficient A U e lam aux a haux else 0 := by
  classical
  rw [retainedCRTLabelCoefficient_root_separation A U e lam main m aux hm haux haux0]
  apply finite_gate_separation
  intro a ha
  rw [canonicalPrimeResidue_prime_parameter A U e aux main a m hm haux hmain hslope]
  constructor
  · rintro ⟨hform, hW, ha, hdiv⟩
    exact ⟨⟨hform, hW, hdiv⟩, ha⟩
  · rintro ⟨⟨hform, hW, hdiv⟩, ha⟩
    exact ⟨hform, hW, ha, hdiv⟩

theorem rootColumnCoefficient_canonical {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) [NeZero (r * short)] (hm : 1 ≤ u * v)
    (haux : aux.Coprime (preSieveModulus U A.modulus)) (haux0 : 0 < aux)
    (hmain : (r * short).Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime (r * short)) :
    rootColumnCoefficient A U e lam f short u v aux r =
      ∑ a ∈ retainedAuxiliaryRoots A e aux,
        (retainedRootCoefficient A U e lam aux a haux : ℂ) * squarefreeArithmeticFactor f r *
          (if u * v ≡ canonicalPrimeResidue A U e aux (r * short) a haux hmain
            [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * short))] then 1 else 0) := by
  classical
  rw [rootColumnCoefficient, retainedCRTLabelCoefficient_canonical A U e lam aux (r * short) (u * v) hm haux haux0 hmain hslope,
    complex_finset_sum, sum_mul]
  apply sum_congr rfl
  intro a ha
  split_ifs <;> simp only [Complex.ofReal_zero, zero_mul, mul_zero, mul_one]

theorem retainedCRTLabelFiber_own_coprime {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) {main m aux : ℕ} (hm : 1 ≤ m)
    {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ retainedCRTLabelFiber A U e S main m aux) : aux.Coprime main := by
  have h := (mem_retainedCRTLabelFiber A U e S main m aux p).mp hp
  have hroot := primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
    (extendDivisor e p.1) (extendDivisor e p.2) main m hm h.2.2.2.1 h.2.2.2.2
  have hret := (extendDivisor_lcm_root_iff A e p.1 p.2 _).mp hroot.2.2
  rw [← h.2.2.1]
  apply Nat.Coprime.prod_left
  intro l hl
  apply A.coordinate_divisors_coprime hroot.1 _ (hret l) hroot.2.1
  intro heq
  cases e.injective heq

theorem rootColumnCoefficient_canonical_data {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v)
    (hc : rootColumnCoefficient A U e lam f short u v aux r ≠ 0) :
    0 < aux ∧ 0 < r * short ∧ aux.Coprime (preSieveModulus U A.modulus) ∧
      (r * short).Coprime (preSieveModulus U A.modulus * aux) ∧
      (A.primeSlopes (e (.inl 1))).Coprime (r * short) := by
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A U e lam f short u v aux r hc).1
  have h := (mem_retainedCRTLabelFiber A U e lam.support (r * short) (u * v) aux p).mp hp
  have hroot := primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
    (extendDivisor e p.1) (extendDivisor e p.2) (r * short) (u * v) hm h.2.2.2.1 h.2.2.2.2
  have hcop := retainedCRTLabelFiber_coprime A U e lam.support hm hp
  have hown := retainedCRTLabelFiber_own_coprime A U e lam.support hm hp
  have hauxpos := retainedLabelFiber_label_pos A e lam.support (retainedCRTLabelFiber_root A U e lam.support hm hp).2
  exact ⟨hauxpos, Nat.pos_of_dvd_of_pos hroot.2.1
    ((Nat.zero_le _).trans_lt (primeForm_gt_variable A (e (.inl 1)) _)), hcop.1, hcop.2.mul_right hown.symm,
    A.slope_coprime_of_divisor (e (.inl 1)) hroot.2.1⟩

/-- The λ weights are attached only to fixed auxiliary polynomial roots;
the long WF factor and the HB variables enter through separate factors. -/
def canonicalRootColumn {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) : ℂ := by
  classical
  exact if hmain0 : 0 < r * short then
    letI : NeZero (r * short) := ⟨hmain0.ne'⟩
    if h : 0 < aux ∧ aux.Coprime (preSieveModulus U A.modulus) ∧
      (r * short).Coprime (preSieveModulus U A.modulus * aux) ∧
      (A.primeSlopes (e (.inl 1))).Coprime (r * short) then
      ∑ a ∈ retainedAuxiliaryRoots A e aux,
        (retainedRootCoefficient A U e lam aux a h.2.1 : ℂ) * squarefreeArithmeticFactor f r *
          (if u * v ≡ canonicalPrimeResidue A U e aux (r * short) a h.2.1 h.2.2.1
            [MOD A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * (r * short))] then 1 else 0)
    else 0 else 0

theorem rootColumnCoefficient_eq_canonical {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v) :
    rootColumnCoefficient A U e lam f short u v aux r = canonicalRootColumn A U e lam f short u v aux r := by
  classical
  unfold canonicalRootColumn
  split_ifs with hmain0 h
  · letI : NeZero (r * short) := ⟨hmain0.ne'⟩
    exact rootColumnCoefficient_canonical A U e lam f short u v aux r hm h.2.1 h.1 h.2.2.1 h.2.2.2
  · by_contra hc
    have hd := rootColumnCoefficient_canonical_data A U e lam f short u v aux r hm hc
    exact h ⟨hd.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  · by_contra hc
    exact hmain0 (rootColumnCoefficient_canonical_data A U e lam f short u v aux r hm hc).2.1

theorem scaledRootPairLabelCoefficient_eq_canonical {k n : ℕ} {ι : Type*}
    (A : IntegerTemplate k) (U : ℕ) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ) (R : Region ι)
    {z : Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ) :
    scaledRootPairLabelCoefficient A U e lam f z d =
      if A.primeSlopes (e (.inl 1)) ∣ z.1 then
        canonicalRootColumn A U e lam f z.2.1 (z.1 / A.primeSlopes (e (.inl 1))) z.2.2.1 (d (false, false)) (d (false, true)) *
          star (canonicalRootColumn A U e lam f z.2.1 (z.1 / A.primeSlopes (e (.inl 1))) z.2.2.2 (d (true, false)) (d (true, true))) else 0 := by
  classical
  unfold scaledRootPairLabelCoefficient
  by_cases hdiv : A.primeSlopes (e (.inl 1)) ∣ z.1
  · have hm₁ : 1 ≤ (z.1 / A.primeSlopes (e (.inl 1))) * z.2.2.1 :=
      region_scaled_column_product_pos R hz _ hdiv false
    have hm₂ : 1 ≤ (z.1 / A.primeSlopes (e (.inl 1))) * z.2.2.2 :=
      region_scaled_column_product_pos R hz _ hdiv true
    rw [ite_eq_left hdiv, ite_eq_left hdiv, rootPairLabelCoefficient,
      rootColumnCoefficient_eq_canonical A U e lam f z.2.1 (z.1 / A.primeSlopes (e (.inl 1))) z.2.2.1 (d (false, false)) (d (false, true)) hm₁,
      rootColumnCoefficient_eq_canonical A U e lam f z.2.1 (z.1 / A.primeSlopes (e (.inl 1))) z.2.2.2 (d (true, false)) (d (true, true)) hm₂]
  · rw [ite_eq_right hdiv, ite_eq_right hdiv]

attribute [local irreducible] sieveDimension M26

theorem sieveTypeIILabelCoefficient_eq_canonical {n : ℕ} {ι : Type*}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (f : ArithmeticFunction ℂ) (R : Region ι)
    {z : Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ) :
    sieveTypeIILabelCoefficient A e N hN f z d =
      if A.primeSlopes (e (.inl 1)) ∣ z.1 then
        canonicalRootColumn A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) f z.2.1
          (z.1 / A.primeSlopes (e (.inl 1))) z.2.2.1 (d (false, false)) (d (false, true)) *
          star (canonicalRootColumn A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) f z.2.1
            (z.1 / A.primeSlopes (e (.inl 1))) z.2.2.2 (d (true, false)) (d (true, true))) else 0 :=
  scaledRootPairLabelCoefficient_eq_canonical A _ e _ f R hz d

end

end Erdos287.PairPrimeMoment
