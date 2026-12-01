import Erdos287.ClassicalDI.NonSpectral.Density.SieveFreeze

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open Erdos287.SinglePrimeMoment Erdos287.PairPrimeMoment Finset

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def freezeError (N : ℝ) : ℝ :=
  (12 * (sieveDimension : ℝ) * Real.log N / ((rhoPrimeCutoff N : ℝ) - 1)) *
    (1 + Real.log N) ^ (12 * sieveDimension) * (2 : ℝ) ^ (sieveDimension ^ 5)

theorem freezeError_nonneg {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 0 ≤ freezeError N := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hy : (1 : ℝ) < rhoPrimeCutoff N := by
    have hh := (rhoPrimeCutoff_bounds_M26 (Threshold.legacy_quarter_le hN)).1
    exact_mod_cast (show 1 < rhoPrimeCutoff N by omega)
  unfold freezeError
  positivity

theorem canonicalRetainedMain_eq_normalizedMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {q : ℕ} (hq : 0 < q)
    (hqW : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)) :
    Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) q =
      (A.primeSlopes (e (.inl 0)) : ℂ)⁻¹ *
        ((preSieveModulus (preSieveCutoff sieveDimension) A.modulus).totient : ℂ)⁻¹ *
        (q.totient : ℂ)⁻¹ * normalizedMain (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * q)
          (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) := by
  rw [canonicalRetainedMain_eq_finiteMain A e (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hq hqW, normalizedMain, Nat.totient_mul hqW.symm]
  have hWφ : ((preSieveModulus (preSieveCutoff sieveDimension) A.modulus).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (preSieveModulus_pos _ _)).ne'
  have hqφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  push_cast
  field_simp
  rfl

theorem canonicalMain_stage_rho_error_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {r s : ℕ} (hr : SieveModel.complexCoefficient A e N hN L R r ≠ 0)
    (hs : SieveModel.actualRhoCoefficient A N s ≠ 0) :
    ‖Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (r * s) - (r.totient : ℂ)⁻¹ * Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) s‖ ≤
      freezeError N / ((A.primeSlopes (e (.inl 0)) : ℝ) *
        (preSieveModulus (preSieveCutoff sieveDimension) A.modulus).totient * r.totient * s.totient) := by
  let W := preSieveModulus (preSieveCutoff sieveDimension) A.modulus
  let lam := SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun hz ↦ hr (hz ▸ ArithmeticFunction.map_zero))
  have hρ := ClassicalDI.FactorableUpper.rhoExpandedCoefficient_support _ _ (by norm_num [δ]) (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hs
  have hs0 : 0 < s := hρ.1
  have hsW : s.Coprime W := hρ.2.2.1
  have hrW : r.Coprime W := actualTwoStage_coprime_preSieve_M0 A e hD N hN L R hr
  have hrs : r.Coprime s := (SieveModel.rho_coprime_twoStage_support A e N hN L R hs hr).symm
  have heq : Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (r * s) - (r.totient : ℂ)⁻¹ * Dispersion.canonicalRetainedMain A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) s =
      (A.primeSlopes (e (.inl 0)) : ℂ)⁻¹ * (W.totient : ℂ)⁻¹ * (r.totient : ℂ)⁻¹ * (s.totient : ℂ)⁻¹ *
        (normalizedMain (W * s * r) lam - normalizedMain (W * s) lam) := by
    rw [canonicalRetainedMain_eq_normalizedMain A e N hN (Nat.mul_pos hr0 hs0) (hrW.mul_left hsW),
      canonicalRetainedMain_eq_normalizedMain A e N hN hs0 hsW, Nat.totient_mul hrs]
    have hm : W * (r * s) = W * s * r := by ring
    rw [show preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (r * s) = W * s * r from hm]
    push_cast
    simp only [mul_inv_rev]
    dsimp only [W, lam]
    ring
  have hWs : 0 < W * s := Nat.mul_pos (preSieveModulus_pos _ _) hs0
  have hb := sieve_normalizedMain_large_prime_error_M0 (W := W * s) A e hD hWs N hN L R hr
  rw [norm_sub_rev] at hb
  rw [heq, norm_mul]
  have hc : ‖(A.primeSlopes (e (.inl 0)) : ℂ)⁻¹ * (W.totient : ℂ)⁻¹ *
      (r.totient : ℂ)⁻¹ * (s.totient : ℂ)⁻¹‖ =
      ((A.primeSlopes (e (.inl 0)) : ℝ) * W.totient * r.totient * s.totient)⁻¹ := by
    simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_inv_rev]
    ring
  rw [hc]
  simpa only [freezeError, div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left hb (show 0 ≤ ((A.primeSlopes (e (.inl 0)) : ℝ) * W.totient * r.totient * s.totient)⁻¹ by positivity)


end
end Erdos287.ClassicalDI.NonSpectral.Density
