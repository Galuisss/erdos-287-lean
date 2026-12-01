import Erdos287.RatioAverage.Orthogonality
import BombieriVinogradov.Assembly.VaughanMeanValue.FourierBridge
import BombieriVinogradov.Helpers.RealAnalysis.QuadraticCumulativeTail

/-! The explicit bilinear large-sieve bound for all large primitive conductors. -/

namespace Erdos287.RatioAverage

open scoped Classical
open _root_.BombieriVinogradov.LargeSieve
open _root_.BombieriVinogradov.VaughanMeanValue

theorem norm_characterSum_inv (s : Finset ℕ) (b : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    ‖characterSum s b χ⁻¹‖ = ‖characterSum s (fun n => star (b n)) χ‖ := by
  have heq : characterSum s b χ⁻¹ = star (characterSum s (fun n => star (b n)) χ) := by
    simp only [characterSum, star_sum, star_mul, star_star, MulChar.star_apply', mul_comm]
  rw [heq, norm_star]

noncomputable def primitiveProductNorm (a b : ℕ → ℂ) (M q : ℕ) : ℝ :=
  ∑ χ ∈ primitiveCharacters q,
    ‖characterSum (Finset.Icc 1 M) a χ‖ * ‖characterSum (Finset.Icc 1 M) b χ⁻¹‖

theorem primitiveProductNorm_nonneg (a b : ℕ → ℂ) (M q : ℕ) :
    0 ≤ primitiveProductNorm a b M q := Finset.sum_nonneg (fun _ _ => by positivity)

theorem primitive_product_cumulative (a b : ℕ → ℂ) (M Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) / q.totient * primitiveProductNorm a b M q) ≤
      (36 * Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
        ((M : ℝ) + (Q : ℝ) ^ 2) := by
  have hraw := nonmaximalBilinearLargeSieve M M Q a (fun n => star (b n)) hQ
  have hbmass : coefficientMass (fun n => star (b n)) M = coefficientMass b M := by
    simp only [coefficientMass, norm_star]
  rw [positiveCoefficientMass_eq_coefficientMass, positiveCoefficientMass_eq_coefficientMass,
    hbmass] at hraw
  have heq : (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) / q.totient * primitiveProductNorm a b M q) =
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ primitiveCharacters q, ‖bilinearCharacterProduct a (fun n => star (b n)) M M q χ‖ := by
    apply Finset.sum_congr rfl
    intro q _hq
    congr 1
    apply Finset.sum_congr rfl
    intro χ _hχ
    rw [norm_characterSum_inv]
    simp only [bilinearCharacterProduct, positiveCharacterSum_eq_sum_nat, norm_mul, characterSum]
  rw [heq]
  apply hraw.trans_eq
  have hfactor : 0 ≤ 36 * ((M : ℝ) + (Q : ℝ) ^ 2) := by positivity
  rw [Real.sqrt_mul hfactor, Real.sqrt_mul hfactor]
  have hsq := Real.sq_sqrt hfactor
  nlinarith [mul_nonneg (Real.sqrt_nonneg (coefficientMass a M))
    (Real.sqrt_nonneg (coefficientMass b M))]

/-- Reciprocal-totient primitive bilinear mean, with no dyadic or asymptotic constants. -/
theorem primitive_product_large_conductors (a b : ℕ → ℂ) (M R Q : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    (∑ r ∈ Finset.Ioc R Q, primitiveProductNorm a b M r / r.totient) ≤
      (36 * Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
        (2 * (M : ℝ) / R + 2 * Q) := by
  let F : ℕ → ℝ := fun r => (r : ℝ) / r.totient * primitiveProductNorm a b M r
  have hF (r : ℕ) : 0 ≤ F r :=
    mul_nonneg (by positivity) (primitiveProductNorm_nonneg a b M r)
  have hscale : 0 ≤ 36 * Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M) := by positivity
  have hbound := _root_.BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    F (36 * Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) M 0 1
    hscale (Nat.cast_nonneg M) (by norm_num) (by norm_num) hF hR hRQ
    (fun k hk _hkQ => by simpa only [zero_mul, one_mul, add_zero] using primitive_product_cumulative a b M k hk)
  have heq : (∑ r ∈ Finset.Ioc R Q, F r / (r : ℝ)) =
      ∑ r ∈ Finset.Ioc R Q, primitiveProductNorm a b M r / r.totient := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrpos : (r : ℝ) ≠ 0 := by
      have : 0 < r := by have := (Finset.mem_Ioc.mp hr).1; omega
      exact_mod_cast this.ne'
    dsimp [F]
    field_simp
  rw [heq] at hbound
  simpa only [zero_mul, zero_add, add_zero, mul_one] using hbound

/-- Coprimality restrictions on the coefficient sequences only lower their square masses. -/
theorem coprime_coefficientMass_le (a : ℕ → ℂ) (M d : ℕ) :
    coefficientMass (fun n => if Nat.Coprime n d then a n else 0) M ≤ coefficientMass a M := by
  apply Finset.sum_le_sum
  intro n _hn
  dsimp only
  split_ifs <;> simp

theorem primitive_product_large_conductors_coprime (a b : ℕ → ℂ) (M d R Q : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    (∑ r ∈ Finset.Ioc R Q,
      primitiveProductNorm (fun n => if Nat.Coprime n d then a n else 0)
        (fun n => if Nat.Coprime n d then b n else 0) M r / r.totient) ≤
      (36 * Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M)) *
        (2 * (M : ℝ) / R + 2 * Q) := by
  apply (primitive_product_large_conductors _ _ M R Q hR hRQ).trans
  gcongr
  · exact coprime_coefficientMass_le a M d
  · exact coprime_coefficientMass_le b M d

end Erdos287.RatioAverage
