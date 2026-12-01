module

public import Erdos287.MaassPoincare.StripEnergyDensity.HorocycleProjection
public import Erdos287.MaassPoincare.EnergyLinearity

@[expose] public section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter
open scoped ContDiff Topology MatrixGroups

noncomputable section

lemma coordinateDerivative_heightSupport {F : UpperHalfPlane → ℂ} {b B : ℝ}
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (d : ℂ) :
    ∀ z, coordinateDerivative F z d ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
  intro z hz
  by_contra hh
  have hout : z.im < b ∨ B < z.im := not_and_or.mp hh |>.imp lt_of_not_ge lt_of_not_ge
  have hgerm : F =ᶠ[𝓝 z] (0 : UpperHalfPlane → ℂ) := by
    rcases hout with hlo | hhi
    · filter_upwards [(isOpen_lt UpperHalfPlane.continuous_im continuous_const).mem_nhds hlo] with t ht
      change F t = 0
      by_contra hn
      exact (not_le_of_gt ht) (hcut t hn).1
    · filter_upwards [(isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds hhi] with t ht
      change F t = 0
      by_contra hn
      exact (not_le_of_gt ht) (hcut t hn).2
  apply hz
  rw [coordinateDerivative_congr_nhds hgerm, coordinateDerivative_zero, zero_apply]

lemma coordinateDerivative_periodic {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (k : ℤ) (z : UpperHalfPlane) :
    coordinateDerivative F ((k : ℝ) +ᵥ z) = coordinateDerivative F z := by
  let g : SL(2, ℤ) := ModularGroup.T ^ k
  have hg (t : UpperHalfPlane) : g • t = (k : ℝ) +ᵥ t :=
    UpperHalfPlane.modular_T_zpow_smul t k
  have he : (fun t => F (g • t)) = F := funext (fun t => (congrArg F (hg t)).trans (hper k t))
  have hden : UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z = 1 := by
    change (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) = 1
    simp [g, ModularGroup.coe_T_zpow]
  have hh := coordinateDerivative_mobius g z ((hF (g • z)).differentiableAt (by simp))
  rw [he, hg, hden] at hh
  apply ContinuousLinearMap.ext
  intro d
  simpa only [one_pow, div_one, one_smul, ContinuousLinearMap.comp_apply, one_apply_eq_self]
    using congrArg (fun L : ℂ →L[ℝ] ℂ => L d) hh.symm

lemma horizontalDerivative_periodic {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (k : ℤ) (z : UpperHalfPlane) :
    horizontalDerivative F ((k : ℝ) +ᵥ z) = horizontalDerivative F z :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (coordinateDerivative_periodic hF hper k z)

lemma verticalDerivative_periodic {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (k : ℤ) (z : UpperHalfPlane) :
    verticalDerivative F ((k : ℝ) +ᵥ z) = verticalDerivative F z :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) (coordinateDerivative_periodic hF hper k z)

lemma partialSum_heightSupport {F : UpperHalfPlane → ℂ} {b B : ℝ}
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (I : Finset ℤ) :
    ∀ z, partialSum I F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
  intro z hz
  by_contra hh
  apply hz
  apply Finset.sum_eq_zero
  intro n hn
  have hcoeff : coefficient F n z.im = 0 := by
    by_contra hc
    exact hh (coefficient_heightSupport hcut n z.im hc)
  exact mul_eq_zero_of_left hcoeff _

lemma partialSum_periodic (I : Finset ℤ) (F : UpperHalfPlane → ℂ) (k : ℤ) (z : UpperHalfPlane) :
    partialSum I F ((k : ℝ) +ᵥ z) = partialSum I F z := by
  unfold partialSum
  apply Finset.sum_congr rfl
  intro n hn
  rw [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re, add_comm (k : ℝ) z.re, phase_add_int]

lemma partialSum_coordinateSmooth {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (I : Finset ℤ) :
    CoordinateSmooth (partialSum I F) := by
  intro z
  change ContDiffAt ℝ ∞ (fun w => ∑ n ∈ I, seed n (coefficient F n) (UpperHalfPlane.ofComplex w)) (z : ℂ)
  exact ContDiffAt.sum (fun n _ => seed_coordinate_contDiffAt n (coefficient_contDiff hF hb hcut n) z)

lemma horizontalDerivative_partialSum {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (I : Finset ℤ) : horizontalDerivative (partialSum I F) = partialSum I (horizontalDerivative F) := by
  funext z
  change coordinateDerivative (fun t => ∑ n ∈ I, seed n (coefficient F n) t) z 1 = _
  rw [coordinateDerivative_finset_sum I _ z
    (fun n _ => (seed_coordinate_contDiffAt n (coefficient_contDiff hF hb hcut n) z).differentiableAt (by simp))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [coordinateDerivative_seed_one n (coefficient_contDiff hF hb hcut n)]
  rw [coefficient_horizontalDerivative hF hper]
  ring

lemma verticalDerivative_partialSum {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (I : Finset ℤ) : verticalDerivative (partialSum I F) = partialSum I (verticalDerivative F) := by
  funext z
  change coordinateDerivative (fun t => ∑ n ∈ I, seed n (coefficient F n) t) z Complex.I = _
  rw [coordinateDerivative_finset_sum I _ z
    (fun n _ => (seed_coordinate_contDiffAt n (coefficient_contDiff hF hb hcut n) z).differentiableAt (by simp))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [coordinateDerivative_seed_I n (coefficient_contDiff hF hb hcut n), coefficient_deriv hF hb hcut]

end

end Erdos287.MaassPoincare.StripEnergyDensity
