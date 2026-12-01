import Erdos287.RootDistributionReduction.UnitPairPoisson
import Erdos287.RootDistributionReduction.UnitShortBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

attribute [local instance] lcmNeZero

def periodicResidueFrequency (M : ℝ) (q : ℕ) [NeZero q] (z : ZMod q) (h : ℤ) : ℂ :=
  (M / (q : ℝ) : ℂ) * 𝓕 (DICutoff.schwartzPhi DICutoff.order) ((M / (q : ℝ)) * h) *
    ZMod.stdAddChar ((h : ZMod q) * z)

theorem periodicCutoffFrequency_sum_comm (M : ℝ) (q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) (H : Finset ℤ) :
    (∑ h ∈ H, periodicCutoffFrequency M q F h) =
      ∑ z : ZMod q, F z * ∑ h ∈ H, periodicResidueFrequency M q z h := by
  simp only [periodicCutoffFrequency, periodicResidueFrequency, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro h hh
  ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unit_residue_cutoff_tail_M26 {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (q : ℕ) [NeZero q] (z : ZMod q) (hz : IsUnit z) :
    ‖Poisson.progression (Poisson.rescale (DICutoff.schwartzPhi DICutoff.order) M
        (zero_lt_one.trans_le hM).ne') q z.val -
      (∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q 1⌋₊,
        periodicResidueFrequency M q z h)‖ ≤ N ^ (-90 : ℝ) := by
  have hc : z.val.Coprime q := (ZMod.isUnit_iff_coprime z.val q).mp
    (by simpa only [ZMod.natCast_zmod_val] using hz)
  have hres : longInverseResidue q z.val 1 = z.val := by
    simp only [longInverseResidue, Nat.cast_one, ZMod.inv_one, mul_one, ZMod.natCast_zmod_val]
  have he (h : ℤ) : singleRootFrequency M q z.val 1 h = periodicResidueFrequency M q z h := by
    rw [singleRootFrequency, ← singleRootFrequency_phase q z.val 1 (by simp) h, hres,
      fourier_nat_residue, ZMod.natCast_zmod_val]
    rfl
  have hb := singleRootCutoffCount_tail_M26 hN hM hMN q z.val 1 hc
  rw [singleRootCutoffCount_eq_progression (zero_lt_one.trans_le hM) q z.val 1 hc,
    ite_eq_left (by simp : Nat.Coprime 1 q), hres] at hb
  simpa only [he] using hb

theorem unit_supported_periodic_cutoff_tail_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (q : ℕ) [NeZero q] (F : ZMod q → ℂ) (hF : ∀ z, ¬IsUnit z → F z = 0) :
    ‖periodicCutoffCount M q F -
      (∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q 1⌋₊,
        periodicCutoffFrequency M q F h)‖ ≤ (∑ z : ZMod q, ‖F z‖) * N ^ (-90 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  rw [periodicCutoffCount_eq_progressions (zero_lt_one.trans_le hM), periodicCutoffFrequency_sum_comm,
    ← sum_sub_distrib, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro z hz
  by_cases hu : IsUnit z
  · rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (unit_residue_cutoff_tail_M26 hN hM hMN q z hu) (norm_nonneg _)
  · simpa only [hF z hu, zero_mul, sub_self, norm_zero] using (le_refl (0 : ℝ))

theorem unitDoubleCutoffCount_tail_bound_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    ‖unitDoubleCutoffCount M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ -
      (∑ h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊,
        unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h)‖ ≤
      (4 * (Nat.lcm q₁ q₂ : ℝ) * (∑ v ∈ V₁, ‖β₁ v‖) * ∑ v ∈ V₂, ‖β₂ v‖) * N ^ (-90 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  rw [unitDoubleCutoffCount_eq_periodic]
  have hb := unit_supported_periodic_cutoff_tail_M26 hN hM hMN (Nat.lcm q₁ q₂)
    (unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂)
    (unitPairResidueWeight_nonunit _ _ _ _ hc₁ hc₂ _ _ _ _)
  have he (h : ℤ) : periodicCutoffFrequency M (Nat.lcm q₁ q₂)
      (unitPairResidueWeight q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂) h =
        unitDoubleRootFrequency M q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
    rw [periodicCutoffFrequency, unitPairResidueWeight_phase _ _ _ _ hc₁ hc₂]
    rfl
  simp only [doubleRootHeight, Nat.lcm_one_right, he] at hb
  apply hb.trans
  exact mul_le_mul_of_nonneg_right (unitPairResidueWeight_mass q₁ q₂ c₁ c₂ hc₁ hc₂ V₁ V₂ β₁ β₂)
    (by positivity)

end

end Erdos287.PairPrimeMoment
