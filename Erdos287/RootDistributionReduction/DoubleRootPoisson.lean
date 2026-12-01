import Erdos287.RootDistributionReduction.DoubleRootCRT
import Erdos287.DICutoff
import Erdos287.DIPoisson.Truncation

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory Finset
open scoped SchwartzMap FourierTransform

/-- The actual smooth long-variable count for both retained CRT columns. -/
def doubleRootCutoffCount (M : ℝ) (q₁ q₂ a₁ a₂ : ℕ) : ℂ := by
  classical
  exact ∑' u : ℤ, if u ≡ (a₁ : ℤ) [ZMOD q₁] ∧ u ≡ (a₂ : ℤ) [ZMOD q₂] then
    DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0

theorem doubleRootCutoffCount_finite {M : ℝ} (hM : 0 < M) (q₁ q₂ a₁ a₂ : ℕ) :
    doubleRootCutoffCount M q₁ q₂ a₁ a₂ =
      ∑ u ∈ Icc (0 : ℤ) ⌈5 * M⌉, if u ≡ (a₁ : ℤ) [ZMOD q₁] ∧ u ≡ (a₂ : ℤ) [ZMOD q₂] then
        DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0 := by
  classical
  unfold doubleRootCutoffCount
  apply tsum_eq_sum
  intro u hu
  split_ifs
  · have hnot : ¬(0 ≤ u ∧ u ≤ ⌈5 * M⌉) := fun hh ↦ hu (mem_Icc.mpr hh)
    rcases not_and_or.mp hnot with hlo | hhi
    · have hu0 : (u : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hlo
      have hratio : (u : ℝ) / M ≤ 1 / 2 := (div_le_iff₀ hM).mpr (by nlinarith only [hu0, hM])
      rw [DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_left hratio, Complex.ofReal_zero]
    · have hceil : 5 * M ≤ (⌈5 * M⌉ : ℤ) := Int.le_ceil _
      have hcast : (⌈5 * M⌉ : ℝ) < u := by exact_mod_cast lt_of_not_ge hhi
      have hratio : 5 ≤ (u : ℝ) / M := (le_div_iff₀ hM).mpr (by linarith only [hceil, hcast])
      rw [DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_right hratio, Complex.ofReal_zero]
  · rfl

theorem doubleRootCutoffCount_eq_progression {M : ℝ} (hM : 0 < M) (q₁ q₂ a₁ a₂ : ℕ) :
    doubleRootCutoffCount M q₁ q₂ a₁ a₂ =
      if h : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂] then
        Poisson.progression (Poisson.rescale (DICutoff.schwartzPhi DICutoff.order) M hM.ne')
          (Nat.lcm q₁ q₂) (mergedRootResidue q₁ q₂ a₁ a₂ h) else 0 := by
  classical
  by_cases hc : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂]
  · rw [dite_eq_left hc]
    unfold doubleRootCutoffCount Poisson.progression
    apply tsum_congr
    intro u
    simpa only [Poisson.rescale_apply] using double_root_indicator q₁ q₂ a₁ a₂ u
      (DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M)) |>.trans (dite_eq_left hc)
  · rw [dite_eq_right hc]
    unfold doubleRootCutoffCount
    have hz : ∀ u : ℤ, (if u ≡ (a₁ : ℤ) [ZMOD q₁] ∧ u ≡ (a₂ : ℤ) [ZMOD q₂] then
        DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) else 0) = 0 :=
      fun u ↦ ite_eq_right (fun hu ↦ hc (double_root_compatibility hu.1 hu.2))
    simp only [hz, tsum_zero]

def doubleRootDensity (M : ℝ) (q₁ q₂ a₁ a₂ : ℕ) : ℂ := by
  classical
  exact if a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂] then
    (M / (Nat.lcm q₁ q₂ : ℝ)) • (∫ x : ℝ, DICutoff.schwartzPhi DICutoff.order x) else 0

def doubleRootFrequency (M : ℝ) (q₁ q₂ a₁ a₂ : ℕ) (h : ℤ) : ℂ := by
  classical
  exact if hc : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂] then
    (M / (Nat.lcm q₁ q₂ : ℝ)) •
      ((𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (Nat.lcm q₁ q₂ : ℝ)) * h) *
        fourier h (((mergedRootResidue q₁ q₂ a₁ a₂ hc : ℕ) : ℝ) / (Nat.lcm q₁ q₂ : ℝ) : UnitAddCircle)) else 0

theorem doubleRootCutoffCount_poisson {M : ℝ} (hM : 0 < M) (q₁ q₂ a₁ a₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    doubleRootCutoffCount M q₁ q₂ a₁ a₂ = ∑' h : ℤ, doubleRootFrequency M q₁ q₂ a₁ a₂ h := by
  classical
  have hL : 0 < Nat.lcm q₁ q₂ := Nat.lcm_pos hq₁ hq₂
  have hLR : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast hL
  rw [doubleRootCutoffCount_eq_progression hM]
  by_cases hc : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂]
  · simp only [dite_eq_left hc, doubleRootFrequency, tsum_const_smul'']
    rw [Poisson.progression_eq_tsum_affine _ hL]
    simpa only [Poisson.rescale_apply, Int.cast_natCast] using
      Poisson.tsum_rescaled_affine (DICutoff.schwartzPhi DICutoff.order)
        (mergedRootResidue q₁ q₂ a₁ a₂ hc) hM hLR
  · simp only [dite_eq_right hc, doubleRootFrequency, tsum_zero]

theorem doubleRootFrequency_summable_norm {M : ℝ} (hM : 0 < M) (q₁ q₂ a₁ a₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    Summable (fun h : ℤ ↦ ‖doubleRootFrequency M q₁ q₂ a₁ a₂ h‖) := by
  classical
  by_cases hc : a₁ ≡ a₂ [MOD Nat.gcd q₁ q₂]
  · have hLR : (0 : ℝ) < Nat.lcm q₁ q₂ := by exact_mod_cast Nat.lcm_pos hq₁ hq₂
    have hs : Summable (fun h : ℤ ↦ ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) ((M / (Nat.lcm q₁ q₂ : ℝ)) * h)‖) := by
      simpa only [zero_add] using Poisson.summable_norm_affine (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        0 (M / (Nat.lcm q₁ q₂ : ℝ)) (div_pos hM hLR).ne'
    simpa only [doubleRootFrequency, dite_eq_left hc, norm_smul, norm_mul, fourier_apply, Circle.norm_coe, mul_one] using
      hs.mul_left ‖M / (Nat.lcm q₁ q₂ : ℝ)‖
  · simp only [doubleRootFrequency, dite_eq_right hc, norm_zero]
    exact summable_zero

theorem doubleRootFrequency_zero (M : ℝ) (q₁ q₂ a₁ a₂ : ℕ) :
    doubleRootFrequency M q₁ q₂ a₁ a₂ 0 = doubleRootDensity M q₁ q₂ a₁ a₂ := by
  classical
  unfold doubleRootFrequency doubleRootDensity
  split_ifs <;> simp [Poisson.fourier_zero]

theorem doubleRootCutoffCount_sub_density {M : ℝ} (hM : 0 < M) (q₁ q₂ a₁ a₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    doubleRootCutoffCount M q₁ q₂ a₁ a₂ - doubleRootDensity M q₁ q₂ a₁ a₂ =
      ∑' h : ℤ, if h = 0 then 0 else doubleRootFrequency M q₁ q₂ a₁ a₂ h := by
  classical
  have hs := (doubleRootFrequency_summable_norm hM q₁ q₂ a₁ a₂ hq₁ hq₂).of_norm
  rw [doubleRootCutoffCount_poisson hM q₁ q₂ a₁ a₂ hq₁ hq₂, hs.tsum_eq_add_tsum_ite 0,
    doubleRootFrequency_zero, add_sub_cancel_left]

theorem doubleRootCutoffCount_truncated {M : ℝ} (hM : 0 < M) (q₁ q₂ a₁ a₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (H : ℕ) :
    doubleRootCutoffCount M q₁ q₂ a₁ a₂ =
      (∑ h ∈ DIPoisson.finiteFrequencies H, doubleRootFrequency M q₁ q₂ a₁ a₂ h) +
        ∑' h : {h : ℤ // H < h.natAbs}, doubleRootFrequency M q₁ q₂ a₁ a₂ h.val := by
  classical
  rw [doubleRootCutoffCount_poisson hM q₁ q₂ a₁ a₂ hq₁ hq₂]
  let e : {h : ℤ // h ∉ DIPoisson.finiteFrequencies H} ≃ {h : ℤ // H < h.natAbs} :=
    Equiv.subtypeEquivRight (fun h ↦ by rw [DIPoisson.mem_finiteFrequencies, not_le])
  have htail := e.tsum_eq (fun h ↦ doubleRootFrequency M q₁ q₂ a₁ a₂ h.val)
  change (∑' h : {h : ℤ // h ∉ DIPoisson.finiteFrequencies H}, doubleRootFrequency M q₁ q₂ a₁ a₂ h.val) =
    ∑' h : {h : ℤ // H < h.natAbs}, doubleRootFrequency M q₁ q₂ a₁ a₂ h.val at htail
  have hs := ((doubleRootFrequency_summable_norm hM q₁ q₂ a₁ a₂ hq₁ hq₂).of_norm.sum_add_tsum_subtype_compl
    (DIPoisson.finiteFrequencies H)).symm
  rwa [htail] at hs

theorem doubleRootCutoffCount_truncation_norm {M : ℝ} (hM : 0 < M) (q₁ q₂ a₁ a₂ : ℕ)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (H : ℕ) :
    ‖doubleRootCutoffCount M q₁ q₂ a₁ a₂ -
      (∑ h ∈ DIPoisson.finiteFrequencies H, doubleRootFrequency M q₁ q₂ a₁ a₂ h)‖ ≤
        ∑' h : {h : ℤ // H < h.natAbs}, ‖doubleRootFrequency M q₁ q₂ a₁ a₂ h.val‖ := by
  rw [doubleRootCutoffCount_truncated hM q₁ q₂ a₁ a₂ hq₁ hq₂ H, add_sub_cancel_left]
  exact norm_tsum_le_tsum_norm ((doubleRootFrequency_summable_norm hM q₁ q₂ a₁ a₂ hq₁ hq₂).subtype _)

end

end Erdos287.PairPrimeMoment
