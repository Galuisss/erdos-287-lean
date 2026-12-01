/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
-/
module

public import Erdos287.MaassPoincare.HeightPairing
public import Erdos287.MaassPoincare.GeometricFactorization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory MaassPoincare

noncomputable section

/-- The actual width-one Fourier integral of a horizontal row. -/
def horizontalCoefficient (g : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, g x * phase (-n) x

lemma phase_int_mul (k n : ℤ) (x : ℝ) :
    phase (k * n) x = phase n ((k : ℝ) * x) := by
  unfold phase
  congr 1
  push_cast
  ring

lemma phase_div_nat_add {p : ℕ} (hp : 0 < p) (n j : ℤ) (x : ℝ) :
    phase (-((p : ℤ) * n)) ((x + j) / p) = phase (-n) x := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show -((p : ℤ) * n) = (p : ℤ) * (-n) by ring, phase_int_mul]
  simp only [Int.cast_natCast]
  have he : (p : ℝ) * ((x + (j : ℝ)) / p) = x + j := by field_simp
  rw [he, phase_add_int]

lemma integral_partition_nat {p : ℕ} (hp : 0 < p) (g : ℝ → ℂ) (hg : Continuous g) :
    (∑ j : Fin p, ∫ x in (j : ℝ) / p..((j : ℝ) + 1) / p, g x) =
      ∫ x in (0 : ℝ)..1, g x := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  calc
    _ = ∑ j ∈ Finset.range p, ∫ x in (j : ℝ) / p..((j : ℝ) + 1) / p, g x :=
      Fin.sum_univ_eq_sum_range _ _
    _ = ∫ x in ((0 : ℕ) : ℝ) / p..(p : ℝ) / p, g x := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (intervalIntegral.sum_integral_adjacent_intervals
          (a := fun j : ℕ => (j : ℝ) / p) (n := p)
          (fun j _ => hg.intervalIntegrable _ _))
    _ = _ := by simp [hpR]

/-- The upper-triangular branch sum selects frequency `pn`, with multiplicity `p`. -/
theorem horizontalCoefficient_upper_sum {p : ℕ} (hp : 0 < p) (g : ℝ → ℂ)
    (hg : Continuous g) (n : ℤ) :
    horizontalCoefficient (fun x => ∑ j : Fin p, g ((x + (j : ℝ)) / p)) n =
      (p : ℂ) * horizontalCoefficient g ((p : ℤ) * n) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  let H : ℝ → ℂ := fun x => g x * phase (-((p : ℤ) * n)) x
  have hH : Continuous H := hg.mul (phase_continuous _)
  have he (j : Fin p) :
      (∫ x in (0 : ℝ)..1, g ((x + (j : ℝ)) / p) * phase (-n) x) =
        (p : ℂ) * ∫ x in (j : ℝ) / p..((j : ℝ) + 1) / p, H x := by
    have hfun : (fun x : ℝ => g ((x + (j : ℝ)) / p) * phase (-n) x) =
        fun x => H (x / p + (j : ℝ) / p) := by
      funext x
      rw [← add_div]
      dsimp [H]
      have hphase := phase_div_nat_add hp n (j : ℕ) x
      push_cast at hphase
      rw [hphase]
    rw [hfun, intervalIntegral.integral_comp_div_add H hpR]
    simp only [zero_div, zero_add]
    rw [show (1 : ℝ) / p + (j : ℝ) / p = ((j : ℝ) + 1) / p by ring]
    rfl
  unfold horizontalCoefficient
  simp_rw [Finset.sum_mul]
  have hint (j : Fin p) : IntervalIntegrable
      (fun x : ℝ => g ((x + (j : ℝ)) / p) * phase (-n) x) volume 0 1 :=
    ((hg.comp ((continuous_id.add continuous_const).div_const (p : ℝ))).mul
      (phase_continuous (-n))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint j)]
  simp_rw [he]
  rw [← Finset.mul_sum, integral_partition_nat hp H hH]

lemma phase_fraction_eq_one_iff {p : ℕ} (hp : 0 < p) (n : ℤ) :
    phase n (1 / (p : ℝ)) = 1 ↔ (p : ℤ) ∣ n := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  unfold phase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have he : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
      apply mul_right_cancel₀ hc
      convert hk using 1 <;> push_cast <;> ring
    have he' : (n : ℂ) = (p : ℂ) * k := by
      have hh := (div_eq_iff hpC).mp he
      simpa only [mul_comm] using hh
    exact ⟨k, by exact_mod_cast he'⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    field_simp [hpC]

lemma horizontalCoefficient_dilate_mul {p : ℕ} (hp : 0 < p) (g : ℝ → ℂ)
    (hg : Continuous g) (hper : Function.Periodic g 1) (n : ℤ) :
    horizontalCoefficient (fun x => g ((p : ℝ) * x)) ((p : ℤ) * n) =
      horizontalCoefficient g n := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let H : ℝ → ℂ := fun x => g x * phase (-n) x
  have hH : Continuous H := hg.mul (phase_continuous _)
  have hperiod : Function.Periodic H 1 := by
    intro x
    dsimp [H]
    rw [hper x, show phase (-n) (x + 1) = phase (-n) x by
      simpa only [Int.cast_one] using phase_add_int (-n) 1 x]
  have he : (fun x : ℝ => g ((p : ℝ) * x) * phase (-((p : ℤ) * n)) x) =
      fun x => H ((p : ℝ) * x) := by
    funext x
    dsimp [H]
    rw [show -((p : ℤ) * n) = (p : ℤ) * (-n) by ring, phase_int_mul]
    rfl
  have hlong := hperiod.intervalIntegral_add_zsmul_eq (p : ℤ) 0
    (fun a b => hH.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at hlong
  unfold horizontalCoefficient
  rw [he, intervalIntegral.integral_comp_mul_left H hpR, mul_zero, mul_one, hlong]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← mul_assoc, inv_mul_cancel₀ hpC, one_mul]
  rfl

/-- Integer dilation eliminates exactly the frequencies not divisible by its degree. -/
theorem horizontalCoefficient_dilate {p : ℕ} (hp : 0 < p) (g : ℝ → ℂ)
    (hg : Continuous g) (hper : Function.Periodic g 1) (n : ℤ) :
    horizontalCoefficient (fun x => g ((p : ℝ) * x)) n =
      if (p : ℤ) ∣ n then horizontalCoefficient g (n / (p : ℤ)) else 0 := by
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨m, hm⟩ := hn
    rw [if_pos ⟨m, hm⟩, hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')]
    exact horizontalCoefficient_dilate_mul hp g hg hper m
  · rw [if_neg hn]
    let H : ℝ → ℂ := fun x => g ((p : ℝ) * x) * phase (-n) x
    have hpper : Function.Periodic g (p : ℝ) := by
      simpa only [nsmul_eq_mul, mul_one] using hper.nsmul p
    have hperiod : Function.Periodic H 1 := by
      intro x
      have hgshift : g ((p : ℝ) * (x + 1)) = g ((p : ℝ) * x) := by
        convert hpper ((p : ℝ) * x) using 1 <;> ring
      dsimp [H]
      rw [hgshift, show phase (-n) (x + 1) = phase (-n) x by
        simpa only [Int.cast_one] using phase_add_int (-n) 1 x]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hshift (x : ℝ) : H (x + 1 / (p : ℝ)) = H x * phase (-n) (1 / (p : ℝ)) := by
      have harg : (p : ℝ) * (x + 1 / (p : ℝ)) = (p : ℝ) * x + 1 := by field_simp [hpR]
      dsimp [H]
      rw [harg, hper ((p : ℝ) * x), phase_add]
      ring
    have hi : (∫ x in (0 : ℝ)..1, H (x + 1 / (p : ℝ))) = ∫ x in (0 : ℝ)..1, H x := by
      rw [intervalIntegral.integral_comp_add_right]
      simpa only [zero_add, add_comm (1 : ℝ)] using
        hperiod.intervalIntegral_add_eq (1 / (p : ℝ)) 0
    simp_rw [hshift] at hi
    rw [intervalIntegral.integral_mul_const] at hi
    have hne : phase (-n) (1 / (p : ℝ)) - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h => hn (dvd_neg.mp ((phase_fraction_eq_one_iff hp (-n)).mp h)))
    have hz : (∫ x in (0 : ℝ)..1, H x) * (phase (-n) (1 / (p : ℝ)) - 1) = 0 := by
      linear_combination hi
    exact (mul_eq_zero.mp hz).resolve_right hne

end

end Erdos287.TauCetiPort.Hecke
