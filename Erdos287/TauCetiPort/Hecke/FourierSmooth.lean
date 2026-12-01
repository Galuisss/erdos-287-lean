/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
-/
module

public import Erdos287.TauCetiPort.Hecke.FourierHeight
public import Erdos287.SpectralGap.Hecke.SmoothAction

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare SpectralGap

noncomputable section

/-- The genuine original smooth representative has the exact Hecke Fourier recurrence. -/
theorem smoothHecke_heightFourierCoefficient {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (SpectralGap.Hecke.smoothHeckeCorrespondence hN hp.pos F).val n y =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        ((if (p : ℤ) ∣ n then heightFourierCoefficient F.val (n / (p : ℤ)) ((p : ℝ) * y) else 0) +
          (p : ℂ) * heightFourierCoefficient F.val ((p : ℤ) * n) (y / (p : ℝ))) := by
  rw [SpectralGap.Hecke.smoothHeckeCorrespondence_val hN hp hpN F]
  apply heightFourierCoefficient_normalisedPrimeFunction hp.pos F.val F.property.2.1.continuous _ n hy
  intro z
  have hh := F.property.1 (gammaEffectiveProjection N (translation N 1)) z
  rw [gammaEffectiveProjection_smul] at hh
  change F.val ((ModularGroup.T ^ (1 : ℤ)) • z) = F.val z at hh
  rw [UpperHalfPlane.modular_T_zpow_smul] at hh
  simpa only [Int.cast_one] using hh

end

end Erdos287.TauCetiPort.Hecke
