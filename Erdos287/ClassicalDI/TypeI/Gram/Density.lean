import Erdos287.ClassicalDI.TypeI.Gram.Basic

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Finset MeasureTheory Erdos287.PairPrimeMoment

set_option backward.isDefEq.respectTransparency false

theorem principalMellinRow_continuous (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (α β : ZMod F) (c : ℕ) (A : ℤ) (u : ℕ) :
    Continuous (fun ξ => typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A u) := by
  unfold typeIFirstPrincipalMellinRow typeIFirstMellinColumn geometricMellinPhase
  fun_prop

theorem cutoffClassSource_continuous (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (A : ℤ) (D C : ℝ) (u : ℕ+) :
    Continuous (fun ξ => cutoffClassSource f d R₀ H₀ ξ R H F A D C u) := by
  simp_rw [cutoffClassSource, typeISecondCutoffSquareSource_norm_phi]
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  apply continuous_finsetSum
  intro c _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul ((principalMellinRow_continuous f d R₀ H₀ R H F α β c A _).norm.pow 2)

theorem cutoffClassSource_density_integrable (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ τ a : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r) (F : ℕ) [NeZero F]
    (A : ℤ) (D C : ℝ) (u : ℕ+) :
    Integrable (fun ξ => ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
      cutoffClassSource f d R₀ H₀ ξ R H F A D C u) := by
  simp_rw [cutoffClassSource, typeISecondCutoffSquareSource_norm_phi, mul_sum]
  apply integrable_finsetSum
  intro α _
  apply integrable_finsetSum
  intro β _
  apply integrable_finsetSum
  intro c _
  apply integrable_finsetSum
  intro n _
  have hh := (typeIFirstPrincipalMellinRow_norm_density_integrable f d R₀ H₀ τ a hR₀
    R H hR F α β c A ((u : ℕ) * n) 2).const_mul
      (DICutoff.phi DICutoff.order ((c : ℝ) / C) * DICutoff.phi DICutoff.order ((n : ℝ) / D))
  convert hh using 1
  funext ξ
  ring

theorem density_sqrt_cutoff_integrable (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ τ a : ℝ) (hR₀ : 0 ≤ R₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ R₀ ≤ r) (F : ℕ) [NeZero F]
    (A : ℤ) (D C : ℝ) (u : ℕ+) :
    Integrable (fun ξ => ‖typeIFirstMellinDensity DICutoff.order τ a ξ‖ *
      Real.sqrt (cutoffClassSource f d R₀ H₀ ξ R H F A D C u)) := by
  have hd := (typeIFirstMellinDensity_integrable DICutoff.order τ a).norm
  have hc := cutoffClassSource_density_integrable f d R₀ H₀ τ a hR₀ R H hR F A D C u
  apply (hd.add hc).mono'
  · have hρ : Continuous (typeIFirstMellinDensity DICutoff.order τ a) := by
      unfold typeIFirstMellinDensity
      exact SchwartzMap.continuous _
    exact (hρ.norm.mul ((cutoffClassSource_continuous f d R₀ H₀ R H F A D C u).sqrt)).aestronglyMeasurable
  · filter_upwards [] with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hX := cutoffClassSource_nonneg f d R₀ H₀ ξ R H F A D C u
    have hs : Real.sqrt (cutoffClassSource f d R₀ H₀ ξ R H F A D C u) ≤
        1 + cutoffClassSource f d R₀ H₀ ξ R H F A D C u := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith [sq_nonneg (cutoffClassSource f d R₀ H₀ ξ R H F A D C u)]⟩
    have hh := mul_le_mul_of_nonneg_left hs (norm_nonneg (typeIFirstMellinDensity DICutoff.order τ a ξ))
    simpa only [Pi.add_apply, mul_add, mul_one] using hh

end

end Erdos287.ClassicalDI.TypeI.Gram
