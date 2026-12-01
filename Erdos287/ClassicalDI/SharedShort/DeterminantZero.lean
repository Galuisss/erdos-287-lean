import Erdos287.ClassicalDI.SharedShort.FrozenFamily
import Erdos287.RootDistributionReduction.TypeIISharedShort.NativeZero.Family

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
set_option maxHeartbeats 900000
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

namespace FrozenFamilyData
variable {x : ℝ} (f : FrozenFamilyData x)

theorem determinantZero_bound (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {D C R : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C) (hR : 0 ≤ R)
    (hDR : D ≤ R) (hCRV : C ≤ R * f.coefficients.V) (G : ℝ) :
    ‖f.determinantZero D C G‖ ≤
      x ^ (8 * IntervalMean.v) * (f.coefficients.Q : ℝ) ^ 2 * f.coefficients.Kt *
        R ^ 2 * (f.coefficients.V : ℝ) ^ 2 * f.coefficients.Y := by
  let g := f.coefficients
  have hxold := Threshold.legacy_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le hxold).le
  have hscale : ∀ q₁ ∈ g.A, ∀ q₂ ∈ g.A, ∀ t ∈ Icc 1 g.Kt, g.frequency * (t : ℤ) ≠ 0 := by
    intro q₁ hq₁ q₂ hq₂ t ht
    have htpos : 0 < t := (mem_Icc.mp ht).1
    exact mul_ne_zero g.frequency_ne (by exact_mod_cast htpos.ne')
  have hbeta : ∀ q₁ ∈ g.A, ∀ q₂ ∈ g.A, ∀ t ∈ Icc 1 g.Kt, ∀ n ∈ g.Ns,
      ‖sharedShortAuxClassCoefficient f.cl G g.beta q₁ q₂ t n‖ ≤ x ^ DITail.omega := by
    intro q₁ hq₁ q₂ hq₂ t ht n hn
    exact (sharedShortAuxClassCoefficient_norm_le f.cl G g.beta q₁ q₂ t n).trans
      (g.beta_bound q₁ hq₁ q₂ hq₂ t ht n hn)
  have hz := sharedShortSmoothedProductSource_zero_family_M26 hxold (by norm_num : (0 : ℝ) ≤ 1)
    hR (Nat.cast_nonneg g.V) (Real.one_le_rpow hx1 (by norm_num [DITail.omega]))
    g.A g.Q g.Kt g.A_window g.Ns g.Hs g.V g.Y g.V_pos g.Ns_window g.Hs_window g.Ns_cap
    (by simpa only [one_mul] using le_refl (g.V : ℝ)) (fun _ _ _ => D) (fun _ _ _ => C)
    (fun q₁ _ _ => (f.delta * ((q₁ / f.cl.auxLeft) * f.dR)).toPNat')
    (fun _ q₂ _ => ((q₂ / f.cl.auxRight) * f.dL).toPNat')
    (fun _ _ _ => g.K) (fun _ _ _ => typeISecondCompactPNats C)
    (fun q₁ q₂ t => t * g.ell * g.J q₁ q₂) (fun q₁ q₂ _ => g.J q₁ q₂)
    (sharedShortAuxClassCoefficient f.cl G g.beta)
    (fun _ _ _ => g.mellin) (fun _ _ _ => g.phaseLeft) (fun _ _ _ => g.phaseRight)
    (fun _ _ t => g.frequency * t)
    (fun _ _ _ _ _ _ => hD) (fun _ _ _ _ _ _ => hC)
    (fun _ _ _ _ _ _ => by simpa only [one_mul] using hDR)
    (fun _ _ _ _ _ _ => by simpa only [one_mul] using hCRV) hscale hbeta
  have hJ : g.J = sharedShortMappedClassPeriod f.delta f.cl.auxLeft f.cl.auxRight f.dL f.dR := f.J_eq
  rw [hJ] at hz
  change (∑ q₁ ∈ g.A, ∑ q₂ ∈ g.A, ∑ t ∈ Icc 1 g.Kt,
    ‖sharedShortFrozenSmoothedSource D C f.delta f.cl G g.Ns g.Hs g.K {0} f.dL f.dR t g.ell
      q₁ q₂ g.beta g.mellin g.phaseLeft g.phaseRight (g.frequency * t)‖) ≤ _ at hz
  apply le_trans ?_ hz
  unfold determinantZero sharedShortFrozenSmoothedFamily
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (fun q₂ hq₂ => (norm_sum_le _ _).trans
      (sum_le_sum fun q₁ hq₁ => norm_sum_le _ _)))
  exact le_of_eq sum_comm

end FrozenFamilyData
end
end Erdos287.ClassicalDI.SharedShort
