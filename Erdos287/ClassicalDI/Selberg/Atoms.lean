import Erdos287.SpectralGap.FullBand.SpectralAction
import Erdos287.KuznetsovRadial.BandCoefficientRestriction
import Erdos287.SpectralProbe.SurfaceMeasure

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe
set_option backward.isDefEq.respectTransparency false

lemma surfaceSpectralProjection_norm_sq {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceSpectralProjection hN B hB u‖^2 = (surfaceSpectralMeasure hN u).real B := by
  let P := surfaceSpectralProjection hN B hB
  have hfix : P (P u)=P u := by
    have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
      (surfaceSpectralProjection_inter hN B B hB hB)
    simpa only [inter_self,mul_apply_eq_comp,P] using hh.symm
  have hh := (surfaceSpectralProjection_isStarProjection hN B hB).isSelfAdjoint.isSymmetric u (P u)
  change inner ℂ (P u) (P u)=inner ℂ u (P (P u)) at hh
  rw [hfix] at hh
  have hreal := congrArg (fun z : ℂ => RCLike.re z) hh
  rw [inner_self_eq_norm_sq,surfaceSpectralProjection_inner] at hreal
  exact hreal

lemma radial_atom_nested {N : ℕ} (hN : 0 < N) {T U lam : ℝ} (hTU : T ≤ U)
    (hlam : lam ∈ Icc 0 T) (n : ℤ) (hn : n≠0) :
    surfaceSpectralProjection hN {lam} (measurableSet_singleton lam) (bandRadialCoefficient hN U n hn) =
      surfaceSpectralProjection hN {lam} (measurableSet_singleton lam) (bandRadialCoefficient hN T n hn) := by
  have hsub : ({lam} : Set ℝ) ⊆ Icc 0 T := by intro x hx; simpa only [mem_singleton_iff.mp hx] using hlam
  have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A (bandRadialCoefficient hN U n hn))
    (surfaceSpectralProjection_inter hN {lam} (Icc 0 T) (measurableSet_singleton lam) measurableSet_Icc)
  simp only [inter_eq_left.mpr hsub,mul_apply_eq_comp,bandRadialCoefficient_nested hN hTU n hn] at hh
  exact hh

lemma radial_atom_mass_nested {N : ℕ} (hN : 0 < N) {T U lam : ℝ} (hTU : T ≤ U)
    (hlam : lam ∈ Icc 0 T) (n : ℤ) (hn : n≠0) :
    (surfaceSpectralMeasure hN (bandRadialCoefficient hN U n hn)).real {lam} =
      (surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn)).real {lam} := by
  rw [← surfaceSpectralProjection_norm_sq hN {lam} (measurableSet_singleton lam)
    (bandRadialCoefficient hN U n hn),
    ← surfaceSpectralProjection_norm_sq hN {lam} (measurableSet_singleton lam)
      (bandRadialCoefficient hN T n hn)]
  rw [radial_atom_nested hN hTU hlam n hn]

end
end Erdos287.ClassicalDI.Selberg
