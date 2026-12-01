import Erdos287.DIBilinear.NatColumns
import Erdos287.SpectralProbe.BandMassCompatibility

/-! Original radial gaps and positive natural Fourier carriers. -/

namespace Erdos287.DIAverage

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma radialGap_all_bands_of_quarter {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hgap : ∀ S : ℝ, 1 / 4 ≤ S → SingleExchange.RadialGap hN S I hn0) :
    ∀ S : ℝ, SingleExchange.RadialGap hN S I hn0 := by
  intro S n hnI
  by_cases hS : 1 / 4 ≤ S
  · exact hgap S hS n hnI
  · have hcomm : surfaceSpectralProjection hN (Ioo 0 SingleExchange.lowerExceptionalEdge) measurableSet_Ioo *
        surfaceSpectralProjection hN (Icc 0 S) measurableSet_Icc =
        surfaceSpectralProjection hN (Icc 0 S) measurableSet_Icc *
          surfaceSpectralProjection hN (Ioo 0 SingleExchange.lowerExceptionalEdge) measurableSet_Ioo := by
      rw [← surfaceSpectralProjection_inter hN _ _ measurableSet_Ioo measurableSet_Icc,
        ← surfaceSpectralProjection_inter hN _ _ measurableSet_Icc measurableSet_Ioo]
      congr 1
      exact inter_comm _ _
    have hh := DFunLike.congr_fun hcomm (bandRadialCoefficient hN (1 / 4) n (hn0 n hnI))
    simp only [ContinuousLinearMap.mul_apply] at hh
    rw [bandRadialCoefficient_nested hN (le_of_not_ge hS), hgap (1 / 4) le_rfl n hnI, map_zero] at hh
    exact hh

lemma natCarrier_lower_length (I : Finset ℕ) {P : ℝ} (hnP : ∀ n ∈ I, P ≤ (n : ℝ)) :
    ∀ n ∈ natCarrier I, P ≤ (n.natAbs : ℝ) := by
  intro n hnI
  rcases Finset.mem_image.mp hnI with ⟨m, hm, rfl⟩
  change P ≤ ((m : ℤ).natAbs : ℝ)
  simpa only [Int.natAbs_natCast] using hnP m hm

lemma natCoefficient_conj (a : ℕ → ℂ) : natCoefficient (fun n => conj (a n)) =
    fun n => conj (natCoefficient a n) := rfl

end
end Erdos287.DIAverage
