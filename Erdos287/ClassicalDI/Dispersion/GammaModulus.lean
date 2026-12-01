import Erdos287.ClassicalDI.Dispersion.GammaGeometry
import Erdos287.ClassicalDI.Dispersion.GammaBV

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem gammaDyadicPair_modulus_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    {auxBlock mainBlock : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock) :
    (canonicalPrimeModulus A e p : ℝ) ≤
      x ^ (dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx
  have hx0 := zero_lt_one.trans hx
  obtain ⟨hq, haux⟩ := mem_product.mp hp
  have hqb := largeGammaCarrier_bounds hN0 (mem_filter.mp hq).1
  have hab := retainedLabelCarrier_actual_bounds e
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (mem_filter.mp haux).1
  have hqpow := (dyadicSlice_power_bounds hx _ hq hqb.1).2.le
  have hapow := (dyadicSlice_power_bounds hx _ haux hab.1).2.le
  have hfixed : (A.primeSlopes (e (.inl 0)) : ℝ) * modulus A ≤ x ^ (1 / (10 : ℝ) ^ 18) :=
    (fixed_modulus_le_omega A hD hN _).trans (Real.rpow_le_rpow hN0.le hNx (by norm_num))
  have hfour : (4 : ℝ) ≤ x ^ (1 / (10 : ℝ) ^ 18) :=
    (by norm_num : (4 : ℝ) ≤ 100).trans (hundred_le_omega_power (hN.trans hNx))
  calc
    (canonicalPrimeModulus A e p : ℝ) = ((A.primeSlopes (e (.inl 0)) : ℝ) * modulus A) * p.2 * p.1 := by
      simp only [canonicalPrimeModulus, Nat.cast_mul]
      ring
    _ ≤ (x ^ (1 / (10 : ℝ) ^ 18) * (2 * x ^ dyadicLabelExponent x auxBlock)) *
        (2 * x ^ dyadicLabelExponent x mainBlock) :=
      mul_le_mul (mul_le_mul hfixed hapow (Nat.cast_nonneg _) (by positivity)) hqpow
        (Nat.cast_nonneg _) (by positivity)
    _ = 4 * x ^ (1 / (10 : ℝ) ^ 18 + dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
      ring
    _ ≤ x ^ (1 / (10 : ℝ) ^ 18) *
        x ^ (1 / (10 : ℝ) ^ 18 + dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock) :=
      mul_le_mul_of_nonneg_right hfour (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring

theorem gammaDyadicBlock_of_not_bv {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) {auxBlock mainBlock : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock)
    (hlarge : N ^ (1 / 2 - τ / 4) < (canonicalPrimeModulus A e p : ℝ)) :
    Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) := by
  have hbounds := gammaDyadicPair_exponent_bounds e hN hNx hp
  exact spectralBlock_of_not_bv
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
    ((one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).trans_le hNx) hxN
    hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2
    (gammaDyadicPair_modulus_bound A e hD hN hNx hp) hlarge

theorem non_spectral_cell_moduli_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) {auxBlock mainBlock : ℕ}
    (hnot : ¬Block (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock)) :
    ∀ p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock,
      (canonicalPrimeModulus A e p : ℝ) ≤ N ^ (1 / 2 - τ / 4) := by
  intro p hp
  by_contra hn
  exact hnot (gammaDyadicBlock_of_not_bv A e hD hN hNx hxN hp (lt_of_not_ge hn))

end
end Erdos287.ClassicalDI.Dispersion
