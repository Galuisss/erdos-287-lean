import Erdos287.RootDistributionReduction.GammaDispersion.WindowL1

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIIShared_pair_window_scale_M26 {N M Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hY : 0 < Y)
    (m n : ℕ) (hmn : M * ((m : ℝ) + n) ≤ 10 * Y) :
    pairWindowDerivativeScale DICutoff.order DICutoff.order M
      (Y * N ^ (-typeISmoothingExponent)) m n ≤ N ^ (typeISmoothingExponent + DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let w := Y * N ^ (-typeISmoothingExponent)
  have hw : 0 < w := mul_pos hY (Real.rpow_pos_of_pos hN0 _)
  have hE : 1 ≤ N ^ typeISmoothingExponent := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
  have hratio : M * ((m : ℝ) + n) / w ≤ 10 * N ^ typeISmoothingExponent := by
    apply (div_le_div_of_nonneg_right hmn hw.le).trans_eq
    dsimp only [w]
    rw [Real.rpow_neg hN0.le]
    field_simp
  have hscale : pairWindowDerivativeScale DICutoff.order DICutoff.order M w m n ≤
      (100 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent := by
    have hh := mul_le_mul_of_nonneg_left hratio
      (show (0 : ℝ) ≤ 8 * (DICutoff.order + 1 : ℝ) by positivity)
    have he : pairWindowDerivativeScale DICutoff.order DICutoff.order M w m n =
        16 * (DICutoff.order + 1 : ℝ) +
          8 * (DICutoff.order + 1 : ℝ) * (M * ((m : ℝ) + n) / w) := by
      unfold pairWindowDerivativeScale
      ring
    rw [he]
    nlinarith only [hh, hE, mul_nonneg (sub_nonneg.mpr hE)
      (show 0 ≤ (DICutoff.order + 1 : ℝ) by positivity)]
  have hfixed : 100 * (DICutoff.order + 1 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num [DICutoff.order] : 100 * (DICutoff.order + 1 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 hN)
  exact hscale.trans ((mul_le_mul_of_nonneg_right hfixed (Real.rpow_nonneg hN0.le _)).trans_eq (by
    rw [← Real.rpow_add hN0]
    congr 1
    ring))

end
end Erdos287.PairPrimeMoment
