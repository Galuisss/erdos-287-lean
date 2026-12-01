/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
-/
module

public import Erdos287.TauCetiPort.Hecke.FourierSum
public import Erdos287.TauCetiPort.Hecke.PrimeCommutativity

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare SpectralGap

noncomputable section

lemma heightFourierCoefficient_eq_horizontal (F : UpperHalfPlane → ℂ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F n y = horizontalCoefficient (fun x => F (horocyclePoint x y hy)) n := by
  rw [heightFourierCoefficient_eq F n hy]
  rfl

lemma dilation_horocyclePoint {p : ℕ} (hp : 0 < p) (x y : ℝ) (hy : 0 < y) :
    widthDilation hp • horocyclePoint x y hy =
      horocyclePoint ((p : ℝ) * x) ((p : ℝ) * y) (mul_pos (by exact_mod_cast hp) hy) := by
  apply UpperHalfPlane.ext
  rw [coe_widthDilation_smul]
  apply Complex.ext <;> simp [horocyclePoint]

lemma upperReal_horocyclePoint {p : ℕ} (hp : 0 < p) (j : ℤ) (x y : ℝ) (hy : 0 < y) :
    upperReal hp j • horocyclePoint x y hy =
      horocyclePoint ((x + j) / (p : ℝ)) (y / (p : ℝ))
        (div_pos hy (by exact_mod_cast hp)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  apply UpperHalfPlane.ext
  rw [coe_upperReal_smul]
  apply Complex.ext <;> simp [horocyclePoint, Complex.div_re, Complex.div_im]
  all_goals field_simp [hpR]

lemma horocycleRow_periodic (F : UpperHalfPlane → ℂ)
    (hper : ∀ z, F ((1 : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => F (horocyclePoint x y hy)) 1 := by
  intro x
  change F (horocyclePoint (x + 1) y hy) = F (horocyclePoint x y hy)
  have he : horocyclePoint (x + 1) y hy = (1 : ℝ) +ᵥ horocyclePoint x y hy := by
    simpa only [Int.cast_one] using horocyclePoint_add_int 1 x y hy
  rw [he]
  exact hper _

/-- The actual height Fourier coefficient of the standard normalised Hecke sum. -/
theorem heightFourierCoefficient_normalisedPrimeFunction {p : ℕ} (hp : 0 < p)
    (F : UpperHalfPlane → ℂ) (hF : Continuous F)
    (hper : ∀ z, F ((1 : ℝ) +ᵥ z) = F z) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (normalisedPrimeFunction hp F) n y =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        ((if (p : ℤ) ∣ n then heightFourierCoefficient F (n / (p : ℤ)) ((p : ℝ) * y) else 0) +
          (p : ℂ) * heightFourierCoefficient F ((p : ℤ) * n) (y / (p : ℝ))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpy : 0 < (p : ℝ) * y := mul_pos hpR hy
  have hyp : 0 < y / (p : ℝ) := div_pos hy hpR
  let g : ℝ → ℂ := fun x => F (horocyclePoint x ((p : ℝ) * y) hpy)
  let h : ℝ → ℂ := fun x => F (horocyclePoint x (y / (p : ℝ)) hyp)
  have hg : Continuous g := hF.comp (horocyclePoint_continuous hpy)
  have hh : Continuous h := hF.comp (horocyclePoint_continuous hyp)
  have hrow : (fun x => normalisedPrimeFunction hp F (horocyclePoint x y hy)) =
      fun x => (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        (g ((p : ℝ) * x) + ∑ j : Fin p, h ((x + (j : ℝ)) / p)) := by
    funext x
    unfold normalisedPrimeFunction primeFunction dilationFunction upperSum
    rw [dilation_horocyclePoint]
    simp_rw [upperReal_horocyclePoint]
    push_cast
    rfl
  rw [heightFourierCoefficient_eq_horizontal _ n hy, hrow]
  have he := horizontalCoefficient_hecke hp (Real.sqrt (p : ℝ) : ℂ)⁻¹ g h hg hh
    (horocycleRow_periodic F hper hpy) n
  dsimp [g, h] at he
  rw [← heightFourierCoefficient_eq_horizontal F (n / (p : ℤ)) hpy,
    ← heightFourierCoefficient_eq_horizontal F ((p : ℤ) * n) hyp] at he
  exact he

/-- The pointwise Hecke eigen-equation acts on the actual height coefficients. -/
theorem heightFourierCoefficient_heckeEigen {p : ℕ} (hp : 0 < p)
    (F : UpperHalfPlane → ℂ) (hF : Continuous F)
    (hper : ∀ z, F ((1 : ℝ) +ᵥ z) = F z) (chi : ℂ)
    (hT : normalisedPrimeFunction hp F = fun z => chi * F z)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    chi * heightFourierCoefficient F n y = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
      ((if (p : ℤ) ∣ n then heightFourierCoefficient F (n / (p : ℤ)) ((p : ℝ) * y) else 0) +
        (p : ℂ) * heightFourierCoefficient F ((p : ℤ) * n) (y / (p : ℝ))) := by
  have he := heightFourierCoefficient_normalisedPrimeFunction hp F hF hper n hy
  rw [hT] at he
  have hc : heightFourierCoefficient (fun z => chi * F z) n y =
      chi * heightFourierCoefficient F n y := by
    unfold heightFourierCoefficient
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul chi _
  rw [hc] at he
  exact he

end

end Erdos287.TauCetiPort.Hecke
