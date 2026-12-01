import Erdos287.ClassicalDI.NonSpectral.Principal.PrincipalBudget
import Erdos287.ClassicalDI.NonSpectral.Principal.RhoBudget
import Erdos287.ClassicalDI.NonSpectral.ReferenceBudget

namespace Erdos287.ClassicalDI.NonSpectral.Principal

noncomputable section

open Finset SieveModel Dispersion
open Erdos287.PairPrimeMoment (finiteAbelTransform)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem canonicalRemainingPrincipalError_pair_budget_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalRemainingPrincipalError A e N hN L R)‖ ≤
        (1 / 1000000 : ℝ) * reference A N L R :=
  (canonicalRemainingPrincipalError_Abel_M0 A e hD hN L R hNL hLR hRN).trans
    (tinyPowerSaving_error_le_reference A hD hN L R hwindow
      (by norm_num : (49 / 50 : ℝ) + 1 / (10 : ℝ) ^ 18 ≤ 1))

theorem canonicalRhoUnitPrimeError_pair_budget_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalRhoUnitPrimeError A e N hN L R)‖ ≤
        (1 / 1000000 : ℝ) * reference A N L R :=
  (canonicalRhoUnitPrimeError_Abel_M0 A e hD hN L R hNL hLR hRN).trans
    (tinyPowerSaving_error_le_reference A hD hN L R hwindow
      (by norm_num : (99 / 100 : ℝ) + 1 / (10 : ℝ) ^ 18 ≤ 1))

theorem canonicalRemainingPrimeError_eq_gamma_add_principal_sub_rho {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    canonicalRemainingPrimeError A e N hN L R =
      canonicalGammaLargeUnitPrimeError A e N hN L R +
        canonicalRemainingPrincipalError A e N hN L R - canonicalRhoUnitPrimeError A e N hN L R := by
  funext t
  rw [canonicalRemainingPrimeError_unit_center]
  unfold canonicalRemainingUnitPrimeError
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The entire actual principal-character and small-rho correction is paid before large Gamma. -/
theorem canonicalRemainingPrimeError_gamma_Abel_budget {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 40 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalRemainingPrimeError A e N hN L R) -
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalGammaLargeUnitPrimeError A e N hN L R)‖ ≤
          (2 / 1000000 : ℝ) * reference A N L R := by
  rw [canonicalRemainingPrimeError_eq_gamma_add_principal_sub_rho, map_sub, map_add]
  have hid (a b c : ℂ) : a + b - c - a = b - c := by ring
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add
    (canonicalRemainingPrincipalError_pair_budget_M0 A e hD hN L R hNL hLR hRN hwindow)
    (canonicalRhoUnitPrimeError_pair_budget_M0 A e hD hN L R hNL hLR hRN hwindow)).trans_eq (by ring))

end
end Erdos287.ClassicalDI.NonSpectral.Principal
