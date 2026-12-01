import Erdos287.SinglePrimeMoment.Expansion

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve

def divisorModulus {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (d e : Fin k → ℕ) : ℕ :=
  preSieveModulus U A.modulus * ∏ j, Nat.lcm (d j) (e j)

def primeModulus {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) (d e : Fin k → ℕ) : ℕ :=
  A.primeSlopes i * divisorModulus A U d e

theorem exists_nat_divisor_residue {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (d e : Fin k → ℕ)
    (hpos : ∀ j, 0 < Nat.lcm (d j) (e j))
    (ha : ∀ j, (A.primeSlopes j).Coprime (Nat.lcm (d j) (e j)))
    (hpc : CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (d j) (e j))) :
    ∃ r : ℕ, ∀ n : ℕ,
      (n ≡ 0 [MOD preSieveModulus U A.modulus] ∧ ∀ j, Nat.lcm (d j) (e j) ∣ A.primeForm j n) ↔
        n ≡ r [MOD divisorModulus A U d e] := by
  obtain ⟨r, hr⟩ := exists_affine_crt A.primeSlopes (fun j ↦ Nat.lcm (d j) (e j))
    (preSieveModulus U A.modulus) 0 ha hpc
  let Q := divisorModulus A U d e
  have hQ : 0 < Q := Nat.mul_pos (preSieveModulus_pos _ _) (Finset.prod_pos fun j _ ↦ hpos j)
  let r₀ := (r % (Q : ℤ)).toNat
  have hr₀ : (r₀ : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
    change (((r % (Q : ℤ)).toNat : ℕ) : ℤ) ≡ r [ZMOD (Q : ℤ)]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hQ.ne'))]
    exact Int.mod_modEq _ _
  refine ⟨r₀, fun n ↦ ?_⟩
  have hcast : ∀ j, (A.primeSlopes j : ℤ) * (n : ℤ) + 1 = (A.primeForm j n : ℤ) := by
    intro j
    simp only [IntegerTemplate.primeForm, IntegerTemplate.primeSlopes, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hn := hr (n : ℤ)
  simp only [hcast, Int.natCast_dvd_natCast, Nat.cast_zero] at hn
  constructor
  · intro h
    exact Int.natCast_modEq_iff.mp ((hn.mp ⟨Int.natCast_modEq_iff.mpr h.1, h.2⟩).trans hr₀.symm)
  · intro h
    have ht := hn.mpr ((Int.natCast_modEq_iff.mpr h).trans hr₀)
    exact ⟨Int.natCast_modEq_iff.mp ht.1, ht.2⟩

theorem affine_modEq_iff (a Q n r : ℕ) (ha : 0 < a) :
    a * n + 1 ≡ a * r + 1 [MOD a * Q] ↔ n ≡ r [MOD Q] :=
  ⟨fun h ↦ Nat.ModEq.mul_left_cancel' ha.ne' (h.add_right_cancel' 1),
    fun h ↦ (h.mul_left' a).add_right 1⟩

theorem primeForm_modEq_iff {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (d e : Fin k → ℕ) (n r : ℕ) :
    A.primeForm i n ≡ A.primeForm i r [MOD primeModulus A U i d e] ↔
      n ≡ r [MOD divisorModulus A U d e] :=
  affine_modEq_iff _ _ n r (A.primeSlopes_pos i)

theorem prime_residue_coprime {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    (d e : Fin k → ℕ) (hdi : d i = 1) (hei : e i = 1) {r : ℕ}
    (hr : r ≡ 0 [MOD preSieveModulus U A.modulus])
    (hroot : ∀ j, Nat.lcm (d j) (e j) ∣ A.primeForm j r) :
    (A.primeForm i r).Coprime (primeModulus A U i d e) := by
  have hslope : (A.primeForm i r).Coprime (A.primeSlopes i) :=
    (A.slope_coprime_of_divisor i (dvd_refl _)).symm
  have hW := A.primeForm_coprime_preSieve_of_modEq hr i
  have hq : ∀ j, (A.primeForm i r).Coprime (Nat.lcm (d j) (e j)) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp [hdi, hei]
    · exact A.coordinate_divisors_coprime hr (Ne.symm hji) (dvd_refl _) (hroot j)
  exact hslope.mul_right (hW.mul_right (Nat.Coprime.prod_right (fun j _ ↦ hq j)))

theorem totient_mul_of_prime_support {a W : ℕ} (ha : 0 < a)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ W) : Nat.totient (a * W) = a * Nat.totient W := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha1 : a = 1
    · subst a
      simp
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
    let b := a / p
    have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd ha hpa) hp.pos
    have hba : b < a := Nat.div_lt_self ha hp.one_lt
    have heq : p * b = a := Nat.mul_div_cancel' hpa
    have hpW := hprimes p hp hpa
    have hbpr : ∀ q : ℕ, q.Prime → q ∣ b → q ∣ W := fun q hq hqb ↦
      hprimes q hq (hqb.trans (by rw [← heq]; exact dvd_mul_left _ _))
    calc
      Nat.totient (a * W) = Nat.totient (p * (b * W)) := by rw [← heq]; ring_nf
      _ = p * Nat.totient (b * W) := Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hpW b)
      _ = p * (b * Nat.totient W) := by rw [ih b hba hb hbpr]
      _ = a * Nat.totient W := by rw [← mul_assoc, heq]

theorem slope_prime_dvd_preSieve {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {p : ℕ} (hp : p.Prime) (hpa : p ∣ A.primeSlopes i) : p ∣ preSieveModulus U A.modulus :=
  dvd_preSieveModulus_of_dvd A.modulus_pos.ne' hp (hpa.trans (A.primeSlopes_dvd_modulus i))

theorem totient_slope_mul_preSieve {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) :
    Nat.totient (A.primeSlopes i * preSieveModulus U A.modulus) =
      A.primeSlopes i * Nat.totient (preSieveModulus U A.modulus) :=
  totient_mul_of_prime_support (A.primeSlopes_pos i) (fun _ hp hpa ↦ slope_prime_dvd_preSieve A U i hp hpa)

theorem primeModulus_totient {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k) (d e : Fin k → ℕ)
    (hpc : CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (d j) (e j))) :
    Nat.totient (primeModulus A U i d e) = A.primeSlopes i * Nat.totient (preSieveModulus U A.modulus) *
      ∏ j, Nat.totient (Nat.lcm (d j) (e j)) := by
  let q := fun j ↦ Nat.lcm (d j) (e j)
  have hWj (j : Fin k) : (preSieveModulus U A.modulus).Coprime (q j) := by
    have hj0 : (0 : Fin (k + 1)) ≠ j.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_succ] at hv
      omega
    exact hpc hj0
  have hWq : (preSieveModulus U A.modulus).Coprime (∏ j, q j) := Nat.Coprime.prod_right (fun j _ ↦ hWj j)
  have haq : (A.primeSlopes i).Coprime (∏ j, q j) := by
    apply Nat.coprime_of_dvd'
    intro p hp hpa hpq
    exact hWq.gcd_eq_one ▸ Nat.dvd_gcd (slope_prime_dvd_preSieve A U i hp hpa) hpq
  have hpairs : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (fun j l ↦ (q j).Coprime (q l)) := by
    intro j _ l _ hjl
    exact hpc (fun h ↦ hjl (Fin.succ_inj.mp h))
  have hφ : Nat.totient (∏ j, q j) = ∏ j, Nat.totient (q j) := by
    exact ArithmeticFunction.IsMultiplicative.map_prod q ArithmeticFunction.isMultiplicative_totient Finset.univ hpairs
  unfold primeModulus divisorModulus
  rw [← mul_assoc, Nat.totient_mul (haq.mul_left hWq), totient_slope_mul_preSieve, hφ]

end

end Erdos287.SinglePrimeMoment
