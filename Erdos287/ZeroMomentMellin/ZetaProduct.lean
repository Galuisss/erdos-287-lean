import Erdos287.ZeroMomentMellin.EulerProduct
import Erdos287.EulerFactors.RestrictedProduct
import Erdos287.ZetaApprox
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients EulerFactors
open scoped Topology

theorem reciprocal_mul_primePower {p : ℝ} (hp : 0 < p) (z : ℂ) :
    ((1 / p : ℝ) : ℂ) * primePower p z = (p : ℂ) ^ (-(1 + z)) := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Complex.ofReal_div, Complex.ofReal_one, one_div, ← Complex.cpow_neg_one, primePower,
    ← Complex.cpow_add _ _ hpC]
  congr 1
  ring

theorem coordinateModel_hasProd {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    HasProd (fun p : Nat.Primes ↦ coordinateModel (1 / (p : ℝ)) (primePower p z)
      (primePower p w) (primePower p (z + w))) (ZetaApprox.coordinateZetaFactor z w) := by
  have hz1 : 1 < (1 + z).re := by simpa using hz
  have hw1 : 1 < (1 + w).re := by simpa using hw
  have hzw1 : 1 < (1 + (z + w)).re := by simpa using add_pos hz hw
  have hZ := (riemannZeta_eulerProduct_hasProd hz1).inv₀ (riemannZeta_ne_zero_of_one_lt_re hz1)
  have hW := (riemannZeta_eulerProduct_hasProd hw1).inv₀ (riemannZeta_ne_zero_of_one_lt_re hw1)
  have hZW := riemannZeta_eulerProduct_hasProd hzw1
  have hp := (hZ.mul hW).mul hZW
  have heq : (fun p : Nat.Primes ↦
      ((1 - (p : ℂ) ^ (-(1 + z)))⁻¹)⁻¹ * ((1 - (p : ℂ) ^ (-(1 + w)))⁻¹)⁻¹ *
        (1 - (p : ℂ) ^ (-(1 + (z + w))))⁻¹) =
      (fun p : Nat.Primes ↦ coordinateModel (1 / (p : ℝ)) (primePower p z)
        (primePower p w) (primePower p (z + w))) := by
    funext p
    unfold coordinateModel
    simp only [inv_inv]
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.property.pos
    rw [reciprocal_mul_primePower hpR z, reciprocal_mul_primePower hpR w,
      reciprocal_mul_primePower hpR (z + w)]
    rfl
  rw [heq] at hp
  convert hp using 1
  unfold ZetaApprox.coordinateZetaFactor
  ring

theorem primeModel_hasProd {k : ℕ} (z z' : Fin k → ℂ)
    (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    HasProd (fun p : Nat.Primes ↦ primeModel p z z')
      (∏ i, ZetaApprox.coordinateZetaFactor (z i) (z' i)) :=
  hasProd_prod fun i _ ↦ coordinateModel_hasProd (hz i) (hz' i)

theorem primeModel_ne_zero {k : ℕ} {p : ℝ} (hp : 2 ≤ p) (z z' : Fin k → ℂ)
    (hz : ∀ i, 0 ≤ (z i).re) (hz' : ∀ i, 0 ≤ (z' i).re) : primeModel p z z' ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [← exp_coordinateLog (by positivity : 0 ≤ 1 / p)
    ((div_le_iff₀ (by linarith : 0 < p)).mpr (by linarith))
    (norm_primePower_le (by linarith) (hz i)) (norm_primePower_le (by linarith) (hz' i))
    (norm_primePower_le (by linarith) (by simpa only [Complex.add_re] using add_nonneg (hz i) (hz' i)))]
  exact Complex.exp_ne_zero _

def badPrimes (W : ℕ) : Finset Nat.Primes := W.primeFactors.subtype Nat.Prime

set_option backward.isDefEq.respectTransparency false in
theorem mem_badPrimes {W : ℕ} (hW : W ≠ 0) (p : Nat.Primes) :
    p ∈ badPrimes W ↔ (p : ℕ) ∣ W := by
  rw [badPrimes, Finset.mem_subtype, Nat.mem_primeFactors_of_ne_zero hW]
  simp only [p.property, true_and]

def outsidePrimeEquiv (W : ℕ) : OutsidePrime W ≃ {p : Nat.Primes // ¬(p : ℕ) ∣ W} where
  toFun p := ⟨⟨p, p.property.1⟩, p.property.2⟩
  invFun p := ⟨p.val, p.val.property, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem outside_primeModel_hasProd {k W : ℕ} (hW : W ≠ 0) (z z' : Fin k → ℂ)
    (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    HasProd (fun p : OutsidePrime W ↦ primeModel p z z')
      ((∏ i, ZetaApprox.coordinateZetaFactor (z i) (z' i)) /
        ∏ p ∈ badPrimes W, primeModel p z z') := by
  classical
  let g : Nat.Primes → ℂ := fun p ↦ if (p : ℕ) ∣ W then 1 else primeModel p z z'
  have hmod := (primeModel_hasProd z z' hz hz').congr_cofinite₀
    (s := badPrimes W) (g := g)
    (fun p _ ↦ primeModel_ne_zero (by exact_mod_cast p.property.two_le) z z'
      (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le))
    (fun p hp ↦ by simp [g, ← mem_badPrimes hW p, hp])
  have hgprod : (∏ p ∈ badPrimes W, g p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp [g, (mem_badPrimes hW p).mp hp]
  rw [hgprod] at hmod
  simp only [one_div, ← div_eq_mul_inv] at hmod
  have hrest : HasProd (fun p : {p : Nat.Primes // ¬(p : ℕ) ∣ W} ↦ primeModel p.val z z')
      ((∏ i, ZetaApprox.coordinateZetaFactor (z i) (z' i)) /
        ∏ p ∈ badPrimes W, primeModel p z z') := by
    apply (hasProd_subtype_iff_mulIndicator (s := {p : Nat.Primes | ¬(p : ℕ) ∣ W})
      (f := fun p : Nat.Primes ↦ primeModel p z z')).mpr
    convert hmod using 1
    funext p
    by_cases hp : (p : ℕ) ∣ W <;> simp [Set.mulIndicator, g, hp]
  have ht := ((outsidePrimeEquiv W).hasProd_iff).mpr hrest
  convert ht using 1
  funext p
  rfl

theorem coordinateZetaFactor_ne_zero {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    ZetaApprox.coordinateZetaFactor z w ≠ 0 := by
  unfold ZetaApprox.coordinateZetaFactor
  exact div_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by simpa using add_pos hz hw))
    (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by simpa using hz))
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using hw)))

def restrictedZetaModel {k : ℕ} (W : ℕ) (z z' : Fin k → ℂ) : ℂ :=
  (∏ i, ZetaApprox.coordinateZetaFactor (z i) (z' i)) /
    ∏ p ∈ badPrimes W, primeModel p z z'

theorem restrictedZetaModel_ne_zero {k W : ℕ} (z z' : Fin k → ℂ)
    (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    restrictedZetaModel W z z' ≠ 0 := by
  apply div_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ coordinateZetaFactor_ne_zero (hz i) (hz' i)
  · exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
      primeModel_ne_zero (by exact_mod_cast p.property.two_le) z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le)

theorem actualEulerProduct_eq_zetaModel {k U D : ℕ} (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    (∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p p z z') =
      (∏' p : OutsidePrime (preSieveModulus U D), localCorrection p p z z') *
        restrictedZetaModel (preSieveModulus U D) z z' := by
  have hc := correction_multipliable_of_injective hk hU
    (fun p : OutsidePrime (preSieveModulus U D) ↦ (p : ℕ)) Subtype.val_injective
    preSieveOutsidePrime_large (fun p ↦ (p : ℝ))
    (fun _ ↦ by linarith) (fun _ ↦ le_rfl) z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le)
  have hm := outside_primeModel_hasProd (preSieveModulus_pos U D).ne' z z' hz hz'
  have hp := hc.hasProd.mul hm
  have hfun : (fun p : OutsidePrime (preSieveModulus U D) ↦
      localCorrection p p z z' * primeModel p z z') =
      (fun p : OutsidePrime (preSieveModulus U D) ↦ primeLocalFactor p p z z') := by
    funext p
    exact div_mul_cancel₀ _ (primeModel_ne_zero (by exact_mod_cast p.property.1.two_le)
      z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le))
  rw [hfun] at hp
  exact hp.tprod_eq

theorem actualEulerProduct_zetaModel_error {k U D : ℕ} (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U)
    (z z' : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    ‖(∏' p : OutsidePrime (preSieveModulus U D), primeLocalFactor p p z z') /
      restrictedZetaModel (preSieveModulus U D) z z' - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U := by
  rw [actualEulerProduct_eq_zetaModel hk hU z z' hz hz',
    mul_div_cancel_right₀ _ (restrictedZetaModel_ne_zero z z' hz hz')]
  exact preSieve_correctionProduct_error hk hU D (fun p ↦ (p : ℝ))
    (fun _ ↦ by linarith) (fun _ ↦ le_rfl) z z' (fun i ↦ (hz i).le) (fun i ↦ (hz' i).le)

theorem primeDirichletFactor_eulerProduct_zetaModel_error {k U D : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    ‖(∏' p : OutsidePrime (preSieveModulus U D), primeDirichletFactor k N p s s') /
      restrictedZetaModel (preSieveModulus U D) (fun i ↦ mellinShift N (s i)) (fun i ↦ mellinShift N (s' i)) - 1‖ ≤
        100 * (k : ℝ) ^ 2 / U := by
  have hfun : (fun p : OutsidePrime (preSieveModulus U D) ↦ primeDirichletFactor k N p s s') =
      (fun p : OutsidePrime (preSieveModulus U D) ↦ primeLocalFactor p p
        (fun i ↦ mellinShift N (s i)) (fun i ↦ mellinShift N (s' i))) :=
    funext fun p ↦ primeDirichletFactor_eq p.property.1 k N s s'
  rw [hfun]
  exact actualEulerProduct_zetaModel_error hk hU _ _
    (fun i ↦ BFMCoefficients.mellinShift_re_pos hN (s i)) (fun i ↦ BFMCoefficients.mellinShift_re_pos hN (s' i))

theorem primeDirichletFactor_eulerProduct_eq_zetaModel {k U D : ℕ} (hk : 1 ≤ k)
    (hU : 100 * k ^ 2 ≤ U) {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    (∏' p : OutsidePrime (preSieveModulus U D), primeDirichletFactor k N p s s') =
      (∏' p : OutsidePrime (preSieveModulus U D), localCorrection p p
        (fun i ↦ mellinShift N (s i)) (fun i ↦ mellinShift N (s' i))) *
      restrictedZetaModel (preSieveModulus U D) (fun i ↦ mellinShift N (s i)) (fun i ↦ mellinShift N (s' i)) := by
  have hfun : (fun p : OutsidePrime (preSieveModulus U D) ↦ primeDirichletFactor k N p s s') =
      (fun p : OutsidePrime (preSieveModulus U D) ↦ primeLocalFactor p p
        (fun i ↦ mellinShift N (s i)) (fun i ↦ mellinShift N (s' i))) :=
    funext fun p ↦ primeDirichletFactor_eq p.property.1 k N s s'
  rw [hfun]
  exact actualEulerProduct_eq_zetaModel hk hU _ _
    (fun i ↦ BFMCoefficients.mellinShift_re_pos hN (s i)) (fun i ↦ BFMCoefficients.mellinShift_re_pos hN (s' i))

/-- The actual BFM main term, with the zeta coordinate model and every pre-sieve prime retained. -/
theorem zeroMomentMain_eq_zetaModel_integral {k U : ℕ} (A : IntegerTemplate k)
    (hk : 1 ≤ k) (hU : 100 * k ^ 2 ≤ U) {h δ N : ℝ} (hh : 0 < h) (hN : 1 < N) :
    (A.zeroMomentMain U (coefficients k h δ N hh hN) : ℂ) =
      (preSieveModulus U A.modulus : ℂ)⁻¹ *
        ∫ z : (Fin k → ℝ) × (Fin k → ℝ), kernelDensityPair k h δ z *
          (∏' p : OutsidePrime (preSieveModulus U A.modulus), localCorrection p p
            (fun i ↦ mellinShift N (z.1 i)) (fun i ↦ mellinShift N (z.2 i))) *
          restrictedZetaModel (preSieveModulus U A.modulus)
            (fun i ↦ mellinShift N (z.1 i)) (fun i ↦ mellinShift N (z.2 i)) := by
  rw [zeroMomentMain_eq_eulerProduct_integral A U hh hN]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [primeDirichletFactor_eulerProduct_eq_zetaModel hk hU hN]
  ring

end

end Erdos287.ZeroMomentMellin
