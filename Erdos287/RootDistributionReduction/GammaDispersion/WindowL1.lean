import Erdos287.RootDistributionReduction.GammaDispersion.WindowCost
import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set
open scoped Classical SchwartzMap ContDiff

theorem pairProductSchwartz_tsupport_subset (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w L R : ℝ) (m n : ℕ) :
    tsupport (pairProductSchwartz rPhi r hM w L R w L R m n : ℝ → ℂ) ⊆ Icc (0 : ℝ) (5 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  by_contra hh
  have hout : u < 0 ∨ 5 * M < u := by simpa only [Set.mem_Icc, not_and_or, not_le] using hh
  have hz := pairProductCutoff_zero rPhi r hM w L R w L R m n u hout
  exact hu (by change (pairProductCutoff rPhi r M w L R w L R m n u : ℂ) = 0; rw [hz]; rfl)

theorem pairProductSchwartz_normalized_l1 (rPhi r j : ℕ) (hjPhi : j ≤ rPhi + 1)
    (hjr : j ≤ r + 1) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ) (m n : ℕ) :
    M ^ j * (∫ x : ℝ, ‖iteratedDeriv j (pairProductSchwartz rPhi r hM w L R w L R m n : ℝ → ℂ) x‖) ≤
      5 * M * (pairWindowDerivativeScale rPhi r M w m n) ^ j := by
  let ψ := pairProductSchwartz rPhi r hM w L R w L R m n
  have hi := (schwartz_iteratedDeriv_integrable ψ j).norm.const_mul (M ^ j)
  have hz : ∀ x : ℝ, x ∉ Icc (0 : ℝ) (5 * M) → M ^ j * ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖ = 0 := by
    intro x hx
    have hzero : iteratedDeriv j (ψ : ℝ → ℂ) x = 0 := by
      by_contra hn
      exact hx (pairProductSchwartz_tsupport_subset rPhi r hM w L R m n
        ((iteratedDeriv_tsupport_subset (ψ : ℝ → ℂ) j) (subset_closure hn)))
    rw [hzero, norm_zero, mul_zero]
  rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) (5 * M), (pairWindowDerivativeScale rPhi r M w m n) ^ j := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro x hx
      exact pairProductSchwartz_normalized_derivative rPhi r j hjPhi hjr hM hw L R m n x
    _ = _ := by simp [Real.volume_Icc, hM.le]

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem pairProductSchwartz_mean_cost_M26 {N M Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hY : 0 < Y)
    (L R : ℝ) (m n : ℕ) (hmn : M * ((m : ℝ) + n) ≤ 10 * Y) :
    let w := Y * N ^ (-typeISmoothingExponent)
    let ψ := pairProductSchwartz DICutoff.order DICutoff.order hM w L R w L R m n
    (∫ x : ℝ, ‖ψ x‖) ≤ M * N ^ (2 * typeISmoothingExponent + DITail.omega) ∧
      M ^ (2 : ℕ) * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤
        M * N ^ (2 * typeISmoothingExponent + DITail.omega) := by
  dsimp only
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let w := Y * N ^ (-typeISmoothingExponent)
  have hw : 0 < w := mul_pos hY (Real.rpow_pos_of_pos hN0 _)
  let C := pairWindowDerivativeScale DICutoff.order DICutoff.order M w m n
  have hC : 0 ≤ C := by dsimp only [C, pairWindowDerivativeScale]; positivity
  have hE : 1 ≤ N ^ typeISmoothingExponent := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
  have hratio : M * ((m : ℝ) + n) / w ≤ 10 * N ^ typeISmoothingExponent := by
    apply (div_le_div_of_nonneg_right hmn hw.le).trans_eq
    dsimp only [w]
    rw [Real.rpow_neg hN0.le]
    field_simp
  have hscale : C ≤ (100 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent := by
    have hh := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 8 * (DICutoff.order + 1 : ℝ))
    have he : C = 16 * (DICutoff.order + 1 : ℝ) +
        8 * (DICutoff.order + 1 : ℝ) * (M * ((m : ℝ) + n) / w) := by
      dsimp only [C, pairWindowDerivativeScale]
      ring
    rw [he]
    nlinarith only [hh, hE, mul_nonneg (sub_nonneg.mpr hE)
      (show 0 ≤ (DICutoff.order + 1 : ℝ) by positivity)]
  have hC2 := pow_le_pow_left₀ hC hscale 2
  have hE2 : 1 ≤ N ^ (2 * typeISmoothingExponent) := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
  have hfixed : 5 * (1 + (100 * (DICutoff.order + 1 : ℝ)) ^ (2 : ℕ)) ≤ N ^ DITail.omega :=
    (by norm_num [DICutoff.order] : 5 * (1 + (100 * (DICutoff.order + 1 : ℝ)) ^ (2 : ℕ)) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 hN)
  have hbudget : 5 * (1 + C ^ (2 : ℕ)) ≤ N ^ (2 * typeISmoothingExponent + DITail.omega) := by
    have hpow : (N ^ typeISmoothingExponent) ^ (2 : ℕ) = N ^ (2 * typeISmoothingExponent) := by
      rw [← Real.rpow_mul_natCast hN0.le]
      congr 1
      ring
    rw [mul_pow, hpow] at hC2
    apply (show 5 * (1 + C ^ (2 : ℕ)) ≤
      (5 * (1 + (100 * (DICutoff.order + 1 : ℝ)) ^ (2 : ℕ))) * N ^ (2 * typeISmoothingExponent) by
        nlinarith only [hC2, hE2]).trans
    apply (mul_le_mul_of_nonneg_right hfixed (by positivity)).trans_eq
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hzero := pairProductSchwartz_normalized_l1 DICutoff.order DICutoff.order 0 (by omega) (by omega) hM hw L R m n
  have htwo := pairProductSchwartz_normalized_l1 DICutoff.order DICutoff.order 2
    (by norm_num [DICutoff.order]) (by norm_num [DICutoff.order]) hM hw L R m n
  simp only [pow_zero, iteratedDeriv_zero, one_mul] at hzero
  constructor
  · apply hzero.trans
    have hh : 5 ≤ N ^ (2 * typeISmoothingExponent + DITail.omega) :=
      (by nlinarith only [sq_nonneg C] : 5 ≤ 5 * (1 + C ^ (2 : ℕ))).trans hbudget
    nlinarith only [hh, hM]
  · apply htwo.trans
    have hh : 5 * C ^ (2 : ℕ) ≤ N ^ (2 * typeISmoothingExponent + DITail.omega) :=
      (by linarith : 5 * C ^ (2 : ℕ) ≤ 5 * (1 + C ^ (2 : ℕ))).trans hbudget
    nlinarith only [hh, hM]

end

end Erdos287.PairPrimeMoment
