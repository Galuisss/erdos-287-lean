import Erdos287.RootDistributionReduction.PrefixZeroMode.RatioFibreMean
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRatio
import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskExpansion
import Erdos287.RootDistributionReduction.PrefixZeroMode.PhiIntegral

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage
open scoped Classical

theorem divisorMaskedCoefficient_norm_le (B d : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    ‖divisorMaskedCoefficient B d a n‖ ≤ ‖a n‖ := by
  unfold divisorMaskedCoefficient
  split_ifs <;> simp

/-- The actual rough HB short column pays the small-gcd fibre with its exact lcm
weight, including the divisor mask from the first WF column. -/
theorem hbBoxRight_small_gcd_fibre_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) (α : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (hα : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A B R J B₀ d r : ℕ) (hA : 0 < A) (hB : 0 < B)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) (hsmall : ∀ t ∈ S, Nat.gcd (A * t) B ≤ H)
    (ρ : ∀ t : ℕ, (ZMod (Nat.gcd (A * t) B))ˣ)
    {w₁ w₂ u : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hu : 0 ≤ u)
    (L₁ R₁ L₂ R₂ : ℝ) :
    (∑ t ∈ S, (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
      ‖ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
        (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ) * divisorMaskedCoefficient B₀ d α n)
        (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) *
          (if n.Coprime B then (roughArithmetic (Real.exp (v ^ (1 / 4 : ℝ)))
            (dyadicArithmeticFactor (hbBoxRight U j box selection) a) n : ℂ) else 0))
        (Nat.gcd (A * t) B) (ρ t)‖) ≤
      9 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 2) *
        (1 + Real.log R) ^ (2 ^ J) * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  have hmasked : ∀ n ∈ Icc 1 ⌊2 * V⌋₊,
      ‖divisorMaskedCoefficient B₀ d α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 :=
    fun n hn ↦ (divisorMaskedCoefficient_norm_le B₀ d α n).trans (hα n hn)
  have hmean := hbBoxRight_smooth_coprime_ratioMean_bound hk U j a box selection e hmax
    (divisorMaskedCoefficient B₀ d α) hv hVlower hVupper hprod hbox H hH hmasked B r hB
      hw₁ hw₂ hu L₁ R₁ L₂ R₂
  apply (ratioGcdFibre_small_mean_le A B R J ⌊2 * V⌋₊ H hA hB S hS hsmall
    (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ (u * n) : ℂ) * divisorMaskedCoefficient B₀ d α n)
    (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ (u * n) : ℂ) *
      (if n.Coprime B then (roughArithmetic (Real.exp (v ^ (1 / 4 : ℝ)))
        (dyadicArithmeticFactor (hbBoxRight U j box selection) a) n : ℂ) else 0)) ρ).trans
  calc
    _ ≤ (((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
        (1 + Real.log R) ^ (2 ^ J)) *
          (9 * (B.divisors.card : ℝ) ^ 2 * (V ^ 2 * Real.exp (-Real.sqrt v / 2))) :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem phi_integral_weighted_sum_norm_le {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ t ∈ S, 0 ≤ w t) (F : ι → ℝ → ℂ) (hF : ∀ t ∈ S, Continuous (F t))
    (rPhi : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hpoint : ∀ x : ℝ, 0 ≤ x → (∑ t ∈ S, w t * ‖F t x‖) ≤ K) :
    (∑ t ∈ S, w t * ‖∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * F t x‖) ≤ 5 * K := by
  have hh := phi_integral_sum_norm_le S (fun t x ↦ (w t : ℂ) * F t x)
    (fun t ht ↦ continuous_const.mul (hF t ht)) rPhi hK (fun x hx ↦ by
      convert hpoint x hx using 1
      apply sum_congr rfl
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw t ht)])
  convert hh using 1
  apply sum_congr rfl
  intro t ht
  have he : (∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * ((w t : ℂ) * F t x)) =
      (w t : ℂ) * ∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * F t x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw t ht)]

/-- The original physical Phi is integrated only after the fixed-long-variable B2
estimate; both product windows and the exact lcm divisor weight remain present. -/
theorem hbBoxRight_small_gcd_fibre_phi_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) (α : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (hα : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A B R J B₀ d r rPhi : ℕ) (hA : 0 < A) (hB : 0 < B)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 R) (hsmall : ∀ t ∈ S, Nat.gcd (A * t) B ≤ H)
    (ρ : ∀ t : ℕ, (ZMod (Nat.gcd (A * t) B))ˣ)
    {w₁ w₂ M : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hM : 0 ≤ M)
    (L₁ R₁ L₂ R₂ : ℝ) :
    (∑ t ∈ S, (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ) *
      ‖∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) *
        ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
          (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ ((M * x) * n) : ℂ) * divisorMaskedCoefficient B₀ d α n)
          (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ ((M * x) * n) : ℂ) *
            (if n.Coprime B then (roughArithmetic (Real.exp (v ^ (1 / 4 : ℝ)))
              (dyadicArithmeticFactor (hbBoxRight U j box selection) a) n : ℂ) else 0))
          (Nat.gcd (A * t) B) (ρ t)‖) ≤
      45 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 2) *
        (1 + Real.log R) ^ (2 ^ J) * (V ^ 2 * Real.exp (-Real.sqrt v / 2)) := by
  let w : ℕ → ℝ := fun t ↦ (t.divisors.card : ℝ) ^ J / (Nat.lcm (A * t) B : ℝ)
  let F : ℕ → ℝ → ℂ := fun t x ↦
    ratioError (Icc 1 ⌊2 * V⌋₊) (Icc 1 ⌊2 * V⌋₊)
      (fun n ↦ (typeILongCutoff r w₁ L₁ R₁ ((M * x) * n) : ℂ) * divisorMaskedCoefficient B₀ d α n)
      (fun n ↦ (typeILongCutoff r w₂ L₂ R₂ ((M * x) * n) : ℂ) *
        (if n.Coprime B then (roughArithmetic (Real.exp (v ^ (1 / 4 : ℝ)))
          (dyadicArithmeticFactor (hbBoxRight U j box selection) a) n : ℂ) else 0))
      (Nat.gcd (A * t) B) (ρ t)
  have hF (t : ℕ) : Continuous (F t) := by
    apply continuous_ratioError_coefficients
    · intro n
      exact ((Complex.continuous_ofReal.comp
        ((typeILongCutoff_contDiff r w₁ L₁ R₁).continuous.comp
          ((continuous_const.mul continuous_id).mul continuous_const)))).mul continuous_const
    · intro n
      exact ((Complex.continuous_ofReal.comp
        ((typeILongCutoff_contDiff r w₂ L₂ R₂).continuous.comp
          ((continuous_const.mul continuous_id).mul continuous_const)))).mul continuous_const
  have hh := phi_integral_weighted_sum_norm_le S w (fun t ht ↦ by dsimp only [w]; positivity)
    F (fun t ht ↦ hF t) rPhi
    (K := 9 * ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (J + 2) *
      (1 + Real.log R) ^ (2 ^ J) * (V ^ 2 * Real.exp (-Real.sqrt v / 2))) (by positivity)
    (fun x hx ↦ hbBoxRight_small_gcd_fibre_bound hk U j a box selection e hmax α
      hv hVlower hVupper hprod hbox H hH hα A B R J B₀ d r hA hB S hS hsmall ρ
      hw₁ hw₂ (mul_nonneg hM hx) L₁ R₁ L₂ R₂)
  convert hh using 1 <;> ring

end

end Erdos287.PairPrimeMoment
