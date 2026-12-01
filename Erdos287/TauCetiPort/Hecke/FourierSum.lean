/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
-/
module

public import Erdos287.TauCetiPort.Hecke.FourierIntegral

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory MaassPoincare

noncomputable section

theorem horizontalCoefficient_const_mul (c : ℂ) (g : ℝ → ℂ) (n : ℤ) :
    horizontalCoefficient (fun x => c * g x) n = c * horizontalCoefficient g n := by
  unfold horizontalCoefficient
  simp_rw [mul_assoc]
  exact intervalIntegral.integral_const_mul c _

theorem horizontalCoefficient_add (g h : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) (n : ℤ) :
    horizontalCoefficient (fun x => g x + h x) n =
      horizontalCoefficient g n + horizontalCoefficient h n := by
  unfold horizontalCoefficient
  simp_rw [add_mul]
  exact intervalIntegral.integral_add
    ((hg.mul (phase_continuous _)).intervalIntegrable 0 1)
    ((hh.mul (phase_continuous _)).intervalIntegrable 0 1)

/-- The complete two-row Hecke Fourier identity, before inserting the actual heights. -/
theorem horizontalCoefficient_hecke {p : ℕ} (hp : 0 < p) (c : ℂ) (g h : ℝ → ℂ)
    (hg : Continuous g) (hh : Continuous h) (hper : Function.Periodic g 1) (n : ℤ) :
    horizontalCoefficient
      (fun x => c * (g ((p : ℝ) * x) + ∑ j : Fin p, h ((x + (j : ℝ)) / p))) n =
      c * ((if (p : ℤ) ∣ n then horizontalCoefficient g (n / (p : ℤ)) else 0) +
        (p : ℂ) * horizontalCoefficient h ((p : ℤ) * n)) := by
  rw [horizontalCoefficient_const_mul, horizontalCoefficient_add]
  · rw [horizontalCoefficient_dilate hp g hg hper, horizontalCoefficient_upper_sum hp h hh]
  · exact hg.comp (continuous_const.mul continuous_id)
  · exact continuous_finsetSum _ (fun j _ =>
      hh.comp ((continuous_id.add continuous_const).div_const (p : ℝ)))

end

end Erdos287.TauCetiPort.Hecke
