import Erdos287.RootDistributionReduction.ModerateTypeI.PowerHeight
import Erdos287.RootDistributionReduction.ModerateTypeI.LongPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap

theorem typeIJointSchwartz_finite_nat_support (r : ℕ) {wM wX : ℝ}
    (hwM : 0 < wM) (hwX : 0 < wX) (j i L R X Z B v : ℕ)
    (hL : 0 < L) (hZB : Z ≤ B) (hv : 0 < v) :
    ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → typeIJointSchwartz r hwM wX j i L R hL X Z v x = 0 := by
  intro x hx
  rw [typeIJointSchwartz_apply, typeIJointCutoff]
  rcases hx with hx | hx
  · rw [typeILongCutoff_zero_left r hwM (hx.le.trans (Nat.cast_nonneg _)), zero_mul,
      Complex.ofReal_zero, mul_zero]
  · have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have hx0 : 0 ≤ x := (Nat.cast_nonneg B).trans hx.le
    have hzx : (Z : ℝ) ≤ x * v := calc
      (Z : ℝ) ≤ (B : ℝ) := by exact_mod_cast hZB
      _ ≤ x := hx.le
      _ ≤ x * v := le_mul_of_one_le_right hx0 hv1
    rw [typeILongCutoff_zero_right r hwX hzx, mul_zero, Complex.ofReal_zero, mul_zero]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIJointSchwartz_unit_tail_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i X Z B v : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hZB : Z ≤ B) (hv : 0 < v) (hMv : M * v ≤ Y)
    (q c : ℕ) [NeZero q] (hc : c.Coprime q) (hqN : (q : ℝ) ≤ N ^ (3 : ℕ)) :
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖(∑ u ∈ Icc 0 B, ψ u * unitShortColumn {v} (fun _ ↦ 1) q c u) -
      ∑ h ∈ (DIPoisson.finiteFrequencies ⌊typeIPowerHeight N M q⌋₊).erase 0,
        unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) h‖ ≤ N ^ (-97 : ℝ) := by
  classical
  intro ψ
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : 0 < M := by omega
  have hMc : (0 : ℝ) < M := by exact_mod_cast hM0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hMN : (M : ℝ) ≤ N ^ (3 : ℕ) := by
    apply (show (M : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) by exact_mod_cast (show M ≤ 2 * M - 1 by omega)).trans hR
  have hMv' : (M : ℝ) * |(v : ℝ)| ≤ Y := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hMv
  have hder := typeIJointSchwartz_high_l1_M26 hN M Y hM hY j i hR X Z v hMv'
  have hψ := typeIJointSchwartz_finite_nat_support DICutoff.order
    (typeILongWidth_pos hN0 hM0) (typeILongWidth_pos hN0 hY) j i (M - 1) (2 * M - 1) X Z B v (by omega) hZB hv
  have hb := periodicSchwartz_tail_bound ψ B q (unitSingleResidueWeight q c {v} (fun _ ↦ 1)) hψ
    DICutoff.order (by norm_num [DICutoff.order])
    (typeIPowerHeight_ge_two (M := (M : ℝ)) (Q := (q : ℝ)) hN1)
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
  have herase : (∑ h ∈ DIPoisson.finiteFrequencies ⌊typeIPowerHeight N M q⌋₊,
      unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) h) =
      ∑ h ∈ (DIPoisson.finiteFrequencies ⌊typeIPowerHeight N M q⌋₊).erase 0,
        unitSingleSchwartzFrequency ψ q c {v} (fun _ ↦ 1) h := by
    rw [← add_sum_erase _ _ (by simp : (0 : ℤ) ∈ DIPoisson.finiteFrequencies ⌊typeIPowerHeight N M q⌋₊), hz, zero_add]
  rw [herase] at hb
  have hmass : (∑ z : ZMod q, ‖unitSingleResidueWeight q c {v} (fun _ ↦ 1) z‖) ≤ 2 * q := by
    calc
      _ ≤ ∑ _z : ZMod q, (2 : ℝ) := by
        apply sum_le_sum
        intro z hz
        simpa only [unitSingleResidueWeight, sum_singleton, norm_one, mul_one] using
          unitShortColumn_norm_le {v} (fun _ ↦ 1) q c z.val hc
      _ = _ := by simp [mul_comm]
  have htail := typeIPowerHeight_tail_budget_M26 hN hMc hMN hq1
    (integral_nonneg (fun x ↦ norm_nonneg (iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x))) hder
  have hA0 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖ := integral_nonneg (fun x ↦ norm_nonneg _)
  have hH0 : 0 ≤ typeIPowerHeight N M q := (by norm_num : (0 : ℝ) ≤ 2).trans
    (typeIPowerHeight_ge_two (M := (M : ℝ)) (Q := (q : ℝ)) hN1)
  apply hb.trans
  calc
    _ ≤ 4 * (q : ℝ)⁻¹ * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) *
        ((q : ℝ) / typeIPowerHeight N M q) ^ DICutoff.order * typeIPowerHeight N M q * (2 * q) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (q : ℝ) * (8 * (q : ℝ)⁻¹ * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) *
        ((q : ℝ) / typeIPowerHeight N M q) ^ DICutoff.order * typeIPowerHeight N M q) := by ring
    _ ≤ (q : ℝ) * N ^ (-100 : ℝ) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    _ ≤ N ^ (3 : ℕ) * N ^ (-100 : ℝ) := mul_le_mul_of_nonneg_right hqN (by positivity)
    _ = _ := by rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0]; congr 1; norm_num

end

end Erdos287.PairPrimeMoment
