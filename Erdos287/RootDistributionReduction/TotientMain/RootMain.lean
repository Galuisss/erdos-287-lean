import Erdos287.RootDistributionReduction.TotientMain.RootMass
import Erdos287.RootDistributionReduction.TotientMain.Moduli

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment MaynardSieve Finset

def rootMain {k n : ℕ} (A : IntegerTemplate k) (U : ℕ) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (q : ℕ) : ℝ := by
  classical
  exact ∑ aux ∈ retainedLabelCarrier lam.support,
    if h : aux.Coprime (preSieveModulus U A.modulus) ∧ q.Coprime (preSieveModulus U A.modulus * aux) then
      (∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a h.1) /
        ((A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)).totient : ℝ)
    else 0

theorem rootMain_term {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q aux : ℕ)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j) :
    (if h : aux.Coprime (preSieveModulus U A.modulus) ∧ q.Coprime (preSieveModulus U A.modulus * aux) then
      (∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a h.1) /
        ((A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)).totient : ℝ) else 0) =
    ∑ p ∈ lam.support ×ˢ lam.support,
      if (∏ j, Nat.lcm (p.1 j) (p.2 j)) = aux ∧
        CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) ∧
        q.Coprime (preSieveModulus U A.modulus * aux)
      then lam p.1 * lam p.2 / ((A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)).totient : ℝ) else 0 := by
  classical
  split_ifs with h
  · rw [retainedRootCoefficient_sum A U e lam aux hpos h.1, sum_div]
    apply sum_congr rfl
    intro p hp
    by_cases hc : (∏ j, Nat.lcm (p.1 j) (p.2 j)) = aux ∧
        CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (p.1 j) (p.2 j))
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2, h.2⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun hh ↦ hc ⟨hh.1, hh.2.1⟩), zero_div]
  · symm
    apply sum_eq_zero
    intro p hp
    apply ite_eq_right
    rintro ⟨hprod, hc, hq⟩
    have hbase := (base_coprime_product_of_coprimeModuli hc).symm
    rw [hprod] at hbase
    exact h ⟨hbase, hq⟩

/-- The complete root-label sum, before specializing the BFM coefficients. -/
theorem rootMain_eq_tuple_sum {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q : ℕ)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j) :
    rootMain A U e lam q = ∑ p ∈ lam.support ×ˢ lam.support,
      if CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) ∧
          q.Coprime (preSieveModulus U A.modulus * ∏ j, Nat.lcm (p.1 j) (p.2 j))
      then lam p.1 * lam p.2 /
        ((A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * (∏ j, Nat.lcm (p.1 j) (p.2 j)) * q)).totient : ℝ)
      else 0 := by
  classical
  unfold rootMain
  simp_rw [rootMain_term A U e lam q _ hpos]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_eq_single (∏ j, Nat.lcm (p.1 j) (p.2 j))]
  · simp only [true_and]
  · intro aux haux hne
    exact ite_eq_right (fun h ↦ hne h.1.symm)
  · intro hn
    exact (hn (mem_image_of_mem _ hp)).elim

theorem rootMain_eq_finiteMain {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q : ℕ)
    (hpos : ∀ d ∈ lam.support, ∀ j, 0 < d j)
    (hq : q.Coprime (preSieveModulus U A.modulus)) :
    rootMain A U e lam q = (A.primeSlopes (e (.inl 0)) : ℝ)⁻¹ *
      finiteMain (preSieveModulus U A.modulus * q) lam := by
  classical
  have hf := sum_product lam.support lam.support (fun p ↦ lam p.1 * lam p.2 *
    pairDensity (preSieveModulus U A.modulus * q) p.1 p.2)
  rw [rootMain_eq_tuple_sum A U e lam q hpos, finiteMain, ← hf, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hguard : (CoprimeModuli (preSieveModulus U A.modulus) (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) ∧
      q.Coprime (preSieveModulus U A.modulus * ∏ j, Nat.lcm (p.1 j) (p.2 j))) ↔
      CoprimeModuli (preSieveModulus U A.modulus * q) (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) := by
    rw [coprimeModuli_mul_iff, Nat.coprime_mul_iff_right]
    tauto
  unfold pairDensity
  by_cases hc : CoprimeModuli (preSieveModulus U A.modulus * q) (fun j ↦ Nat.lcm (p.1 j) (p.2 j))
  · rw [ite_eq_left hc, ite_eq_left (hguard.mpr hc)]
    have hW := ((coprimeModuli_mul_iff _ _ _).mp hc).1
    have hqprod := ((coprimeModuli_mul_iff _ _ _).mp hc).2
    have hWprod := base_coprime_product_of_coprimeModuli hW
    have hφprod := totient_product_of_coprimeModuli hW
    have hφs := totient_mul_of_prime_support (A.primeSlopes_pos (e (.inl 0)))
      (W := preSieveModulus U A.modulus * (∏ j, Nat.lcm (p.1 j) (p.2 j)) * q)
      (fun p hp hps ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (slope_prime_dvd_preSieve A U (e (.inl 0)) hp hps) _) _)
    have hφ : (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus *
        (∏ j, Nat.lcm (p.1 j) (p.2 j)) * q)).totient =
        A.primeSlopes (e (.inl 0)) * ((preSieveModulus U A.modulus * q).totient * ∏ j, (Nat.lcm (p.1 j) (p.2 j)).totient) := by
      rw [hφs, Nat.totient_mul (hq.symm.mul_left hqprod.symm), Nat.totient_mul hWprod,
        Nat.totient_mul hq.symm, hφprod]
      ring
    rw [hφ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hguard.mp h)), mul_zero, mul_zero]

end

end Erdos287.PairPrimeMoment.TotientMain
