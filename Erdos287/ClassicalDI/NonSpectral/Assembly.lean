import Erdos287.ClassicalDI.NonSpectral.PrimePowers
import Erdos287.ClassicalDI.NonSpectral.SmallModuli.Bridge
import Erdos287.ClassicalDI.NonSpectral.Density.All
import Erdos287.ClassicalDI.NonSpectral.Principal.All

namespace Erdos287.ClassicalDI.NonSpectral

noncomputable section

open Finset SinglePrimeMoment SieveModel Dispersion
open Erdos287.PairPrimeMoment (normalizedMangoldt finiteAbelTransform canonicalWindowLogMass)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem retainedFullSignedRemainder_gamma_large_error_budget {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    ‖retainedFullSignedRemainder A e N hN L R
        (fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalGammaLargeUnitPrimeError A e N hN L R)‖ ≤
          (4 / 1000000 : ℝ) * reference A N L R := by
  have hs := SmallModuli.canonicalGammaSmallNormalizedError_pair_budget_M0 A e hD hN L R hNL hLR hRN hwindow
  have hd := Density.canonicalSignedMain_logMass_pair_budget_M0 A e hD hN L R hNL hLR
  have hp := Principal.canonicalRemainingPrincipalError_pair_budget_M0 A e hD hN L R hNL hLR hRN hwindow
  have hr := Principal.canonicalRhoUnitPrimeError_pair_budget_M0 A e hD hN L R hNL hLR hRN hwindow
  have heq : Principal.canonicalRemainingPrimeError A e N hN L R =
      (canonicalGammaLargeUnitPrimeError A e N hN L R - Principal.canonicalRhoUnitPrimeError A e N hN L R) +
        Principal.canonicalRemainingPrincipalError A e N hN L R := by
    funext t
    exact Principal.canonicalRemainingPrimeError_unit_center A e N hN L R t
  rw [SmallModuli.retainedFullSignedRemainder_split_combinedBV A e N hN L R hLR,
    heq, map_add, map_sub]
  have hid (a b c d f : ℂ) : (a + ((b - c) + d) + f) - b = ((a + d) + f) - c := by ring
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hs hp)) hd)) hr).trans_eq (by ring))

theorem pairRootDistribution_of_largeGammaBudget
    (hΓ : Dispersion.LargeGammaBudget) : SieveModel.PairRootDistribution := by
  intro A hD N hN i j hij
  let e := SieveModelIntegral.twoMarkedEquiv i j hij
  let L := Template145.sieveWindowLower N
  let R := Template145.sieveWindowUpper N
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1000 : (1000 : ℝ) ≤ N :=
    ((by norm_num : (1000 : ℝ) ≤ 2 ^ 10).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num : (10 : ℕ) ≤ 1000))).trans
      ((Threshold.log_ge_two_pow_thousand hN).trans (Real.log_le_self hN0.le))
  have hw := Template145.sieveWindow_bounds hN1000
  have hNL : N ≤ (L : ℝ) := hw.1
  have hRN : (R : ℝ) ≤ 40 * N := hw.2.1
  have hwindow : N / 1000 ≤ (R : ℝ) - L := hw.2.2
  have hLR : L ≤ R := by exact_mod_cast (show (L : ℝ) ≤ R by linarith only [hwindow, hN0])
  have hp := retainedFullSignedRemainder_prime_error_budget A e hD hN L R hNL hRN hwindow
  have hm := retainedFullSignedRemainder_gamma_large_error_budget A e hD hN L R hNL hLR hRN hwindow
  have hg : ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalGammaLargeUnitPrimeError A e N hN L R)‖ ≤ (5 / 1000000 : ℝ) * reference A N L R := by
    simpa only [e, L, R, SieveModelIntegral.twoMarkedEquiv_first, SieveModel.pairReference] using
      hΓ A hD N hN i j hij
  change |D1 A e N hN L R| ≤ momentError * pairReference A N
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  rw [D1_eq_retainedFull]
  have hid (a b c : ℂ) : a = (a - b) + (b - c) + c := by ring
  rw [hid (retainedFullSignedRemainder A e N hN L R (A.primeIndicator (e (.inl 0))))
    (retainedFullSignedRemainder A e N hN L R (fun r => normalizedMangoldt (A.primeForm (e (.inl 0)) r)))
    (finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalGammaLargeUnitPrimeError A e N hN L R))]
  rw [norm_sub_rev] at hp
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add hp hm)) hg).trans_eq
  change (1 / 1000000 : ℝ) * pairReference A N + (4 / 1000000 : ℝ) * pairReference A N +
    (5 / 1000000 : ℝ) * pairReference A N = momentError * pairReference A N
  norm_num [momentError]
  <;> ring

end
end Erdos287.ClassicalDI.NonSpectral
