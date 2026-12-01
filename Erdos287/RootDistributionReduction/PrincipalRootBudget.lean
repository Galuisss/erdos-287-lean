import Erdos287.RootDistributionReduction.CanonicalUnitCenter
import Erdos287.RootDistributionReduction.CanonicalPoissonBudget
import Erdos287.RootDistributionReduction.PoissonCarrierBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem retainedCanonicalDensity_abs_le {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ)
    (hcop : aux.Coprime (preSieveModulus U A.modulus)) (haux : 0 < aux) (hq : 0 < q) :
    |retainedCanonicalDensity A U e lam aux q hcop| ≤
      (∑ a ∈ retainedAuxiliaryRoots A e aux, |retainedRootCoefficient A U e lam aux a hcop|) / q.totient := by
  let Q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)
  have hQ : 0 < Q := canonical_prime_modulus_pos A U e haux hq
  have hφQ : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqQ : q ∣ Q := ⟨A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux), by dsimp only [Q]; ring⟩
  have hφ : (q.totient : ℝ) ≤ Q.totient := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hQ) (Nat.totient_dvd_of_dvd hqQ)
  unfold retainedCanonicalDensity
  rw [← sum_div, abs_div, abs_of_pos hφQ]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hφQ.le).trans
  exact div_le_div_of_nonneg_left (sum_nonneg (fun _ _ ↦ abs_nonneg _)) hφq hφ

attribute [local irreducible] sieveDimension M26

theorem actualCanonicalPrincipalRootWindow_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux X Y : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    |actualCanonicalPrincipalRootWindow A e N hN q aux X Y| ≤
      N ^ (973 / 1000 + 1 / (10 : ℝ) ^ 18) / q.totient := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · rw [actualCanonicalPrincipalRootWindow, dite_eq_left h]
    let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)
    have hQ : 0 < Q := canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) hq
    letI : NeZero Q := ⟨hQ.ne'⟩
    have hsize : (Q : ℝ) ≤ N ^ (11 / 20 : ℝ) := canonical_prime_modulus_le_small_power_M26 A e hD hN h.2.2.1 hqN
    have herr := unitMangoldtWindow_scale_error_M26 A hD hN Q X Y hsize hNX hXY hYN
    have hmass := actual_retainedRootCoefficient_l1_M26 A (preSieveCutoff sieveDimension) e hN
      aux h.1 h.2.1 h.2.2.1
    have hdensity := (retainedCanonicalDensity_abs_le A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux q h.2.1
      (Nat.pos_of_ne_zero h.1.ne_zero) hq).trans (div_le_div_of_nonneg_right hmass hφq.le)
    unfold canonicalPrincipalRootWindow
    rw [abs_mul]
    apply (mul_le_mul hdensity herr (abs_nonneg _) (by positivity)).trans_eq
    rw [Real.rpow_add hN0]
    ring
  · rw [actualCanonicalPrincipalRootWindow, dite_eq_right h, abs_zero]
    positivity

theorem canonicalRetainedPrincipalPrefixError_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q X Y : ℕ)
    (hq : 0 < q) (hqN : (q : ℝ) ≤ N ^ (27 / 50 : ℝ)) (hNX : N ≤ X) (hXY : X ≤ Y)
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    ‖canonicalRetainedPrincipalPrefixError A e N hN q X Y‖ ≤
      N ^ (973 / 1000 + 2 * sieveDelta + 1 / (10 : ℝ) ^ 18) / q.totient := by
  have hN0 := pos_of_M26_quarter_le hN
  have hcard : ((combinedBVAuxiliaryLabels A e N hN).card : ℝ) ≤ N ^ (2 * sieveDelta) := by
    apply le_trans _ (actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN))
    exact_mod_cast (card_filter_le _ _)
  unfold canonicalRetainedPrincipalPrefixError
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _aux ∈ combinedBVAuxiliaryLabels A e N hN, N ^ (973 / 1000 + 1 / (10 : ℝ) ^ 18) / q.totient := by
      apply sum_le_sum
      intro aux haux
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact actualCanonicalPrincipalRootWindow_bound_M26 A e hD hN q aux X Y hq hqN hNX hXY hYN
    _ = ((combinedBVAuxiliaryLabels A e N hN).card : ℝ) * (N ^ (973 / 1000 + 1 / (10 : ℝ) ^ 18) / q.totient) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (2 * sieveDelta) * (N ^ (973 / 1000 + 1 / (10 : ℝ) ^ 18) / q.totient) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← Real.rpow_add hN0]; congr 1; congr 1; ring

end

end Erdos287.PairPrimeMoment
