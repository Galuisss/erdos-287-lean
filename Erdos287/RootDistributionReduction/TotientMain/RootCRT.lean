import Erdos287.RootDistributionReduction.RetainedRootLabels
import Erdos287.RootDistributionReduction.TotientMain.Arithmetic

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment MaynardSieve Finset

theorem retained_coprimeModuli_of_roots {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) {z : ℕ}
    (hz : z ≡ 0 [MOD preSieveModulus U A.modulus]) (q : Fin n → ℕ)
    (hq : ∀ j, q j ∣ A.primeForm (e (.inr j)) z) :
    CoprimeModuli (preSieveModulus U A.modulus) q := by
  intro i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · intro hij; exact (hij rfl).elim
    · intro _
      exact ((A.primeForm_coprime_preSieve_of_modEq hz (e (.inr j))).of_dvd_left (hq j)).symm
  · intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · intro _
      exact (A.primeForm_coprime_preSieve_of_modEq hz (e (.inr i))).of_dvd_left (hq i)
    · intro hij
      apply A.coordinate_divisors_coprime hz _ (hq i) (hq j)
      intro h
      exact hij (congrArg Fin.succ (Sum.inr.inj (e.injective h)))

theorem retained_slopes_coprime_of_coprimeModuli {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (q : Fin n → ℕ)
    (hc : CoprimeModuli (preSieveModulus U A.modulus) q) (j : Fin n) :
    (A.primeSlopes (e (.inr j))).Coprime (q j) := by
  have hj0 : (0 : Fin (n + 1)) ≠ j.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_succ] at hv
    omega
  have hWj := hc hj0
  apply Nat.coprime_of_dvd'
  intro p hp hps hpq
  exact hWj.gcd_eq_one ▸ Nat.dvd_gcd (slope_prime_dvd_preSieve A U (e (.inr j)) hp hps) hpq

/-- The full retained divisor tuple has one literal root modulo its product. -/
theorem exists_unique_retained_root {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (q : Fin n → ℕ) (hq : ∀ j, 0 < q j)
    (hc : CoprimeModuli (preSieveModulus U A.modulus) q) :
    ∃ a : ℕ, a < ∏ j, q j ∧ (∀ j, q j ∣ A.primeForm (e (.inr j)) a) ∧
      ∀ b : ℕ, b < ∏ j, q j → (∀ j, q j ∣ A.primeForm (e (.inr j)) b) → b = a := by
  classical
  choose c hroot using fun j ↦ exists_affine_residue (A.primeSlopes (e (.inr j))) (q j)
    (retained_slopes_coprime_of_coprimeModuli A U e q hc j)
  obtain ⟨r, hr⟩ := Int.crt_equiv univ (fun j ↦ (q j : ℤ)) c (fun i _ j _ hij ↦
    Nat.isCoprime_iff_coprime.mpr (hc (fun h ↦ hij (Fin.succ_inj.mp h))))
  let Q := ∏ j, q j
  have hQ : 0 < Q := prod_pos fun j _ ↦ hq j
  let a := (r % (Q : ℤ)).toNat
  have ha : (a : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
    dsimp only [a]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hQ.ne'))]
    exact Int.mod_modEq _ _
  have hal : a < Q := by
    dsimp only [a]
    exact Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast hQ.ne')) |>.mpr
      (by exact_mod_cast Int.emod_lt_of_pos r (by exact_mod_cast hQ))
  have hspec (b : ℕ) : (∀ j, q j ∣ A.primeForm (e (.inr j)) b) ↔ (b : ℤ) ≡ r [ZMOD (Q : ℤ)] := by
    rw [← show (∏ j ∈ univ, (q j : ℤ)) = (Q : ℤ) by simp only [Q, Nat.cast_prod], ← hr]
    simp only [mem_univ, forall_true_left]
    apply forall_congr'
    intro j
    rw [← hroot j]
    change q j ∣ A.primeSlopes (e (.inr j)) * b + 1 ↔
      (q j : ℤ) ∣ (A.primeSlopes (e (.inr j)) : ℤ) * (b : ℤ) + 1
    norm_cast
  refine ⟨a, hal, (hspec a).mpr ha, fun b hb hbr ↦ ?_⟩
  exact (Int.natCast_modEq_iff.mp (((hspec b).mp hbr).trans ha.symm)).eq_of_lt_of_lt hb hal

/-- Summing the actual CRT representatives counts each compatible tuple once. -/
theorem retained_root_indicator_sum {k m n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin m ⊕ Fin n) ≃ Fin k) (d f : Fin n → ℕ) (aux : ℕ)
    (hprod : (∏ j, Nat.lcm (d j) (f j)) = aux)
    (hpos : ∀ j, 0 < Nat.lcm (d j) (f j))
    (haux : aux.Coprime (preSieveModulus U A.modulus)) :
    (∑ a ∈ range aux, if (∀ j, Nat.lcm (d j) (f j) ∣
      A.primeForm (e (.inr j)) (retainedRootRepresentative A U aux a haux)) then (1 : ℝ) else 0) =
        if CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (d j) (f j)) then 1 else 0 := by
  classical
  have he (a : ℕ) := retained_root_modEq A e d f hprod (retainedRootRepresentative_spec A U aux a haux).1
  by_cases hc : CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (d j) (f j))
  · obtain ⟨a, ha, har, hu⟩ := exists_unique_retained_root A U e _ hpos hc
    rw [ite_eq_left hc, sum_eq_single a]
    · exact ite_eq_left ((he a).mpr har)
    · intro b hb hba
      apply ite_eq_right
      intro hbr
      exact hba (hu b (by simpa only [hprod] using mem_range.mp hb) ((he b).mp hbr))
    · intro hn
      exact (hn (mem_range.mpr (by simpa only [hprod] using ha))).elim
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro a ha
    apply ite_eq_right
    intro hroot
    exact hc (retained_coprimeModuli_of_roots A U e
      (retainedRootRepresentative_spec A U aux a haux).2 _ hroot)

end

end Erdos287.PairPrimeMoment.TotientMain
