import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualMovingCutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

variable {ι : Type*} [Fintype ι] (q : ι → ℕ) [∀ i, NeZero (q i)]
  (c : ι → ℕ) (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)

def finiteUnitCarrierSchwartzFrequency (ψ : 𝓢(ℝ, ℂ)) (h : ℤ) : ℂ :=
  ∑ i, ∑ z, C i * star (C z) *
    unitDoubleSchwartzFrequency ψ (q i) (q z) (c i) (c z) V V β β h

theorem finiteUnitCarrierSchwartzFrequency_summable (hc : ∀ i, (c i).Coprime (q i))
    (ψ : 𝓢(ℝ, ℂ)) : Summable (finiteUnitCarrierSchwartzFrequency q c C V β ψ) := by
  apply summable_sum
  intro i hi
  apply summable_sum
  intro z hz
  exact (unitDoubleSchwartzFrequency_summable ψ (q i) (q z) (c i) (c z) (hc i) (hc z) V V β β).mul_left _

theorem finiteUnitCarrierSchwartz_poisson (hc : ∀ i, (c i).Coprime (q i))
    (ψ : 𝓢(ℝ, ℂ)) (Y : ℕ) (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * ((∑ i, C i * unitShortColumn V β (q i) (c i) u) *
      star (∑ z, C z * unitShortColumn V β (q z) (c z) u))) =
    ∑' h : ℤ, finiteUnitCarrierSchwartzFrequency q c C V β ψ h := by
  let F (i z : ι) (h : ℤ) : ℂ := C i * star (C z) *
    unitDoubleSchwartzFrequency ψ (q i) (q z) (c i) (c z) V V β β h
  have hs (i z : ι) : Summable (F i z) :=
    (unitDoubleSchwartzFrequency_summable ψ (q i) (q z) (c i) (c z) (hc i) (hc z) V V β β).mul_left _
  calc
    _ = ∑ i, ∑ z, ∑' h : ℤ, F i z h := by
      rw [finite_complex_row_square]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro z hz
      rw [unitDoubleSchwartz_poisson ψ Y (q i) (q z) (c i) (c z) (hc i) (hc z) V V β β hψ]
      dsimp only [F]
      rw [tsum_mul_left]
    _ = ∑ i, ∑' h : ℤ, ∑ z, F i z h := by
      apply sum_congr rfl
      intro i hi
      exact (Summable.tsum_finsetSum (fun z hz ↦ hs i z)).symm
    _ = _ := (Summable.tsum_finsetSum (fun i hi ↦ summable_sum (fun z hz ↦ hs i z))).symm

theorem finiteUnitCarrierSmooth_poisson (hc : ∀ i, (c i).Coprime (q i))
    {M : ℝ} (hM : 0 < M) :
    (smoothRowSquare M (fun u ↦ ∑ i, C i * unitShortColumn V β (q i) (c i) u) : ℂ) =
    ∑' h : ℤ, finiteUnitCarrierSchwartzFrequency q c C V β
      (Poisson.rescale (DICutoff.schwartzPhi DICutoff.order) M hM.ne') h := by
  have hψ (x : ℝ) (hx : x < 0 ∨ (⌈5 * M⌉₊ : ℝ) < x) :
      Poisson.rescale (DICutoff.schwartzPhi DICutoff.order) M hM.ne' x = 0 := by
    simp only [Poisson.rescale_apply, DICutoff.schwartzPhi_apply]
    have hz : DICutoff.phi DICutoff.order (x / M) = 0 := by
      rcases hx with hx | hx
      · exact DICutoff.phi_eq_zero_left ((div_le_iff₀ hM).mpr (by linarith))
      · have hh : 5 * M ≤ (⌈5 * M⌉₊ : ℝ) := Nat.le_ceil _
        exact DICutoff.phi_eq_zero_right ((le_div_iff₀ hM).mpr (hh.trans hx.le))
    rw [hz, Complex.ofReal_zero]
  calc
    _ = ∑ u ∈ Icc 0 ⌈5 * M⌉₊,
        Poisson.rescale (DICutoff.schwartzPhi DICutoff.order) M hM.ne' u *
          ((∑ i, C i * unitShortColumn V β (q i) (c i) u) *
            star (∑ z, C z * unitShortColumn V β (q z) (c z) u)) := by
      rw [smoothRowSquare, complex_finset_sum]
      simp only [Complex.ofReal_mul, complex_norm_sq, Poisson.rescale_apply, DICutoff.schwartzPhi_apply]
    _ = _ := finiteUnitCarrierSchwartz_poisson q c C V β hc _ _ hψ

end

end Erdos287.PairPrimeMoment
