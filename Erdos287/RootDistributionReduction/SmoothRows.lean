import Erdos287.DICutoff
import Erdos287.RootDistributionReduction.MovingWindowFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def smoothRowSquare (M : ℝ) (F : ℕ → ℂ) : ℝ :=
  ∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.phi DICutoff.order ((u : ℝ) / M) * ‖F u‖ ^ 2

theorem smoothRowSquare_nonneg (M : ℝ) (F : ℕ → ℂ) : 0 ≤ smoothRowSquare M F :=
  sum_nonneg (fun u hu ↦ mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))

theorem long_rows_smooth_majorant (U : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℂ)
    {M K : ℝ} (hM : 0 < M) (hK : 0 ≤ K)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4) (hw : ∀ u ∈ U, w u ≤ K) :
    (∑ u ∈ U, w u * ‖F u‖ ^ 2) ≤ K * smoothRowSquare M F := by
  have hsub : U ⊆ Icc 0 ⌈5 * M⌉₊ := by
    intro u hu
    have hum : (u : ℝ) ≤ 4 * M := (div_le_iff₀ hM).mp (hU u hu).2
    apply mem_Icc.mpr
    refine ⟨Nat.zero_le _, ?_⟩
    have hceil : (5 * M) ≤ (⌈5 * M⌉₊ : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (u : ℝ) ≤ (⌈5 * M⌉₊ : ℝ) by linarith only [hum, hM, hceil])
  calc
    _ ≤ ∑ u ∈ U, K * (DICutoff.phi DICutoff.order ((u : ℝ) / M) * ‖F u‖ ^ 2) := by
      apply sum_le_sum
      intro u hu
      rw [DICutoff.phi_eq_one ⟨(hU u hu).1, (hU u hu).2⟩, one_mul]
      exact mul_le_mul_of_nonneg_right (hw u hu) (sq_nonneg _)
    _ ≤ ∑ u ∈ Icc 0 ⌈5 * M⌉₊, K * (DICutoff.phi DICutoff.order ((u : ℝ) / M) * ‖F u‖ ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun u hu hnot ↦ mul_nonneg hK
        (mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _)))
    _ = _ := by rw [smoothRowSquare, mul_sum]

/-- The moving product boundary has been removed before smoothing the long
variable; every remaining row has a fixed independent short coefficient. -/
theorem moving_product_rows_smooth_majorant {q : ℕ} [NeZero q] (U V : Finset ℕ)
    (w : ℕ → ℝ) (β : ℕ → ℂ) (C : ℕ → ℕ → ℂ) {A B : ℕ} {M K : ℝ}
    (hAB : A ≤ B) (hB : B < q) (hV : ∀ v ∈ V, v < q) (hM : 0 < M) (hK : 0 ≤ K)
    (hU : ∀ u ∈ U, 1 ≤ (u : ℝ) / M ∧ (u : ℝ) / M ≤ 4)
    (hw0 : ∀ u ∈ U, 0 ≤ w u) (hw : ∀ u ∈ U, w u ≤ K) :
    (∑ u ∈ U, w u * ‖∑ v ∈ V, if A < u * v ∧ u * v ≤ B then β v * C u v else 0‖ ^ 2) ≤
      K * (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        smoothRowSquare M (fun u ↦ ∑ v ∈ V, (β v * ZMod.stdAddChar (m * (v : ZMod q))) * C u v) := by
  have hu0 (u : ℕ) (hu : u ∈ U) : 0 < u := by
    have hreal : M ≤ (u : ℝ) := by simpa only [one_mul] using (le_div_iff₀ hM).mp (hU u hu).1
    have hreal : (0 : ℝ) < u := hM.trans_le hreal
    exact_mod_cast hreal
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlog : 0 ≤ 3 + 2 * Real.log q := by have hh := Real.log_nonneg hq1; linarith only [hh]
  apply (moving_product_rows_sq_le U V w β C hAB hB hu0 hV hw0).trans
  calc
    _ ≤ (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        (K * smoothRowSquare M (fun u ↦ ∑ v ∈ V, (β v * ZMod.stdAddChar (m * (v : ZMod q))) * C u v)) := by
      apply mul_le_mul_of_nonneg_left _ hlog
      apply sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_left (long_rows_smooth_majorant U w _ hM hK hU hw)
        (intervalFrequencyEnvelope_nonneg _)
    _ = _ := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      ring

theorem sum_nat_Icc_eq_int_Icc {α : Type*} [AddCommMonoid α] (K : ℕ) (F : ℕ → α) :
    (∑ u ∈ Icc 0 K, F u) = ∑ u ∈ Icc (0 : ℤ) (K : ℤ), F u.toNat := by
  classical
  apply sum_bij (fun (u : ℕ) hu ↦ (u : ℤ))
  · intro u hu
    exact mem_Icc.mpr ⟨by positivity, by exact_mod_cast (mem_Icc.mp hu).2⟩
  · intro a ha b hb hab
    exact Int.ofNat.inj hab
  · intro z hz
    have hz0 := (mem_Icc.mp hz).1
    have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    refine ⟨z.toNat, mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, hcast⟩
    have hbound := (mem_Icc.mp hz).2
    rw [← hcast] at hbound
    exact_mod_cast hbound
  · intro u hu
    simp only [Int.toNat_natCast]

end

end Erdos287.PairPrimeMoment
