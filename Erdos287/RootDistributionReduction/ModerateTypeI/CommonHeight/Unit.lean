import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Scalar
import Erdos287.RootDistributionReduction.ModerateTypeI.JointSingleTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem unitSingleSchwartz_common_tail_M26 {N M H : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ))
    (ψ : 𝓢(ℝ, ℂ)) (B q c v : ℕ) [NeZero q] (hc : c.Coprime q) (hqN : (q : ℝ) ≤ N ^ (3 : ℕ))
    (hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0)
    (hder : M ^ DICutoff.order * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) ≤
      M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18))
    (hH : typeIPowerHeight N M q ≤ H) :
    ‖(∑ u ∈ Icc 0 B, ψ u * unitShortColumn {v} (fun _ ↦ 1) q c u) -
      ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
        unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) h‖ ≤ N ^ (-97 : ℝ) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hH2 : 2 ≤ H := (typeIPowerHeight_ge_two (M := M) (Q := (q : ℝ)) (one_lt_of_M26_quarter_le hN).le).trans hH
  have hb := periodicSchwartz_tail_bound ψ B q (unitSingleResidueWeight q c {v} (fun _ ↦ 1)) hψ
    DICutoff.order (by norm_num [DICutoff.order]) hH2
  have he (h : ℤ) : periodicSchwartzFrequency ψ q (unitSingleResidueWeight q c {v} (fun _ ↦ 1)) h =
      unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) h := by
    rw [periodicSchwartzFrequency, unitSingleResidueWeight_phase q c hc]
    rfl
  have hphysical : (∑ u ∈ Icc 0 B, ψ u * unitSingleResidueWeight q c {v} (fun _ ↦ 1) (u : ZMod q)) =
      ∑ u ∈ Icc 0 B, ψ u * unitShortColumn {v} (fun _ ↦ 1) q c u := by
    apply sum_congr rfl
    intro u hu
    rw [unitSingleResidueWeight, unitShortColumn_congr _ _ q c _ u (ZMod.natCast_zmod_val _)]
  rw [hphysical] at hb
  simp only [he] at hb
  have hz : unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) 0 = 0 := by
    rw [unitSingleSchwartzFrequency, unitSingleCompletedRoot_zero q c hc, mul_zero]
  have herase : (∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊,
      unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) h) =
      ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
        unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) h := by
    rw [← add_sum_erase _ _ (by simp : (0 : ℤ) ∈ DIPoisson.finiteFrequencies ⌊H⌋₊), hz, zero_add]
  rw [herase] at hb
  have hmass : (∑ z : ZMod q, ‖unitSingleResidueWeight q c {v} (fun _ ↦ 1) z‖) ≤ 2 * q := by
    calc
      _ ≤ ∑ _z : ZMod q, (2 : ℝ) := by
        apply sum_le_sum
        intro z hz
        simpa only [unitSingleResidueWeight, sum_singleton, norm_one, mul_one] using
          unitShortColumn_norm_le {v} (fun _ ↦ 1) q c z.val hc
      _ = _ := by simp [mul_comm]
  have hA0 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖ := integral_nonneg (fun x ↦ norm_nonneg _)
  have htail := typeIPowerHeight_common_tail_budget_M26 hN hM hMN hq1 hA0 hH hder
  apply hb.trans
  calc
    _ ≤ 4 * (q : ℝ)⁻¹ * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) *
        ((q : ℝ) / H) ^ DICutoff.order * H * (2 * q) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (q : ℝ) * (8 * (q : ℝ)⁻¹ * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) *
        ((q : ℝ) / H) ^ DICutoff.order * H) := by ring
    _ ≤ (q : ℝ) * N ^ (-100 : ℝ) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ ≤ N ^ (3 : ℕ) * N ^ (-100 : ℝ) := mul_le_mul_of_nonneg_right hqN (by positivity)
    _ = _ := by rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0]; congr 1; norm_num

end

end Erdos287.PairPrimeMoment
