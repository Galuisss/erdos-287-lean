import Erdos287.RootDistributionReduction.TotientMain.RootMain
import Erdos287.RootDistributionReduction.RetainedCanonicalCenter

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment MaynardSieve Finset

def rootDensity {k n : ℕ} (A : IntegerTemplate k) (U : ℕ) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ) : ℝ := by
  classical
  exact if h : aux.Coprime (preSieveModulus U A.modulus) ∧ q.Coprime (preSieveModulus U A.modulus * aux) then
    retainedCanonicalDensity A U e lam aux q h.1 else 0

theorem rootMain_eq_sum_rootDensity {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q : ℕ) :
    rootMain A U e lam q = ∑ aux ∈ retainedLabelCarrier lam.support, rootDensity A U e lam aux q := by
  classical
  unfold rootMain
  apply sum_congr rfl
  intro aux haux
  unfold rootDensity
  split_ifs
  · unfold retainedCanonicalDensity
    rw [sum_div]
  · rfl

theorem rootMain_restrict_squarefree {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q : ℕ)
    (hsq : ∀ d ∈ lam.support, ∀ j, Squarefree (d j)) :
    rootMain A U e lam q =
      ∑ aux ∈ (retainedLabelCarrier lam.support).filter
        (fun aux ↦ Squarefree aux ∧ aux.Coprime (preSieveModulus U A.modulus)),
        rootDensity A U e lam aux q := by
  classical
  rw [rootMain_eq_sum_rootDensity]
  symm
  apply sum_subset (filter_subset _ _)
  intro aux haux hnot
  unfold rootDensity
  split_ifs with h
  · have hnsq : ¬Squarefree aux := fun hs ↦ hnot (mem_filter.mpr ⟨haux, hs, h.1⟩)
    unfold retainedCanonicalDensity
    apply sum_eq_zero
    intro a ha
    have hz : retainedRootCoefficient A U e lam aux a h.1 = 0 := by
      by_contra hc
      exact hnsq (retainedLabelCoefficient_squarefree A e lam
        (retainedRootRepresentative_spec A U aux a h.1).2 hsq hc)
    rw [hz, zero_div]
  · rfl

attribute [local irreducible] sieveDimension M26

theorem actualCanonicalRootDensity_eq_rootDensity {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {aux q : ℕ} (haux : aux ∈ combinedBVAuxiliaryLabels A e N hN) (hq : 0 < q)
    (hqW : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)) :
    actualCanonicalRootDensity A e N hN q aux = rootDensity A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux q := by
  classical
  have hh := combinedBV_auxiliary_data A e N hN haux
  have hslope : (A.primeSlopes (e (.inl 1))).Coprime q := by
    apply Nat.coprime_of_dvd'
    intro p hp hps hpq
    exact hqW.gcd_eq_one ▸ Nat.dvd_gcd hpq (slope_prime_dvd_preSieve A _ _ hp hps)
  by_cases hmain : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)
  · have hgood : actualPoissonLabelGood A e N 1 aux q := by
      exact ⟨hh.1, hh.2.1, hh.2.2, by simpa only [mul_one] using hq,
        by simpa only [mul_one] using hmain, by simpa only [mul_one] using hslope⟩
    rw [actualCanonicalRootDensity, dite_eq_left hgood, rootDensity, dite_eq_left ⟨hh.2.1, hmain⟩]
  · have hbad : ¬actualPoissonLabelGood A e N 1 aux q := by
      intro hg
      exact hmain (by simpa only [mul_one] using hg.2.2.2.2.1)
    rw [actualCanonicalRootDensity, dite_eq_right hbad, rootDensity,
      dite_eq_right (fun h ↦ hmain h.2)]

/-- The actual canonical root density is the arbitrary-modulus BFM totient main. -/
theorem canonicalRetainedMain_eq_finiteMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {q : ℕ} (hq : 0 < q)
    (hqW : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)) :
    canonicalRetainedMain A e N hN q = (A.primeSlopes (e (.inl 0)) : ℂ)⁻¹ *
      (finiteMain (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * q)
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) : ℂ) := by
  have hroot := rootMain_eq_finiteMain A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) q
    (fun d hd ↦ (sieveMarkedCoefficients_support e (one_lt_of_M26_quarter_le hN) hd).1) hqW
  have hrestrict := rootMain_restrict_squarefree A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) q
    (fun d hd j ↦ sieveMarkedCoefficients_squarefree e (one_lt_of_M26_quarter_le hN) hd j)
  rw [hrestrict] at hroot
  have hcast := congrArg Complex.ofReal hroot
  push_cast at hcast
  rw [← hcast]
  unfold canonicalRetainedMain
  apply sum_congr rfl
  intro aux haux
  exact congrArg Complex.ofReal (actualCanonicalRootDensity_eq_rootDensity A e N hN haux hq hqW)

end

end Erdos287.PairPrimeMoment.TotientMain
