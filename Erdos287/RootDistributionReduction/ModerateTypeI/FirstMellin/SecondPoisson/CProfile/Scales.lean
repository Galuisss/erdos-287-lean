import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Mellin

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

def typeISecondPhysicalArgument (u v c h w : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt (h * w) / (Real.sqrt u * v * c)

def typeISecondCPhaseScale (Y P Q C u v : ℝ) : ℝ :=
  4 * Real.pi * Y * Real.sqrt (P * Q) / (Real.sqrt u * v * C)

theorem typeISecond_log_window {x : ℝ} (hx : 0 < x) (hlo : 7 / 50 ≤ x) (hhi : x ≤ 8) :
    -2 ≤ Real.log x ∧ Real.log x ≤ 4 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := (by norm_num : (27 / 10 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have he2 : (729 / 100 : ℝ) ≤ Real.exp 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) he 2
    norm_num only [Real.exp_one_pow, Nat.cast_ofNat] at hh
    exact hh
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 4
    norm_num only [Real.exp_one_pow, Nat.cast_ofNat] at hh
    exact hh
  constructor
  · apply (Real.le_log_iff_exp_le hx).mpr
    rw [Real.exp_neg]
    have hpos := Real.exp_pos (2 : ℝ)
    have hi : (Real.exp 2)⁻¹ ≤ (7 / 50 : ℝ) := by
      rw [← one_div]
      apply (div_le_iff₀ hpos).mpr
      norm_num at he2 ⊢
      nlinarith
    exact hi.trans hlo
  · exact (Real.log_le_iff_le_exp hx).mpr (hhi.trans (by norm_num at he4 ⊢; linarith))

theorem typeISecondCPhase_product {Y P Q C u v c h w : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    (c / C) * (Y * typeISecondPhysicalArgument u v c h w) =
      typeISecondCPhaseScale Y P Q C u v * Real.sqrt ((h / P) * (w / Q)) := by
  have hs : Real.sqrt (P * Q) * Real.sqrt ((h / P) * (w / Q)) = Real.sqrt (h * w) := by
    rw [← Real.sqrt_mul (mul_pos hP hQ).le]
    congr 1
    field_simp
  unfold typeISecondCPhaseScale typeISecondPhysicalArgument
  calc
    _ = (4 * Real.pi * Y / (Real.sqrt u * v * C)) * Real.sqrt (h * w) := by field_simp
    _ = (4 * Real.pi * Y / (Real.sqrt u * v * C)) *
        (Real.sqrt (P * Q) * Real.sqrt ((h / P) * (w / Q))) := by rw [hs]
    _ = _ := by ring

theorem typeISecondCPhase_log {Y P Q C u v c h w : ℝ}
    (hY : 0 < Y) (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    Real.log (c / C) = Real.log (typeISecondCPhaseScale Y P Q C u v) +
      (Real.log (h / P) + Real.log (w / Q)) / 2 -
        Real.log (Y * typeISecondPhysicalArgument u v c h w) := by
  have hp := congrArg Real.log (typeISecondCPhase_product hP hQ hC hu hv hc hh hw (Y := Y))
  have hX : 0 < typeISecondPhysicalArgument u v c h w := by unfold typeISecondPhysicalArgument; positivity
  have hK : 0 < typeISecondCPhaseScale Y P Q C u v := by unfold typeISecondCPhaseScale; positivity
  rw [Real.log_mul (div_pos hc hC).ne' (mul_pos hY hX).ne',
    Real.log_mul hK.ne' (Real.sqrt_pos.mpr (mul_pos (div_pos hh hP) (div_pos hw hQ))).ne',
    Real.log_sqrt (mul_pos (div_pos hh hP) (div_pos hw hQ)).le,
    Real.log_mul (div_pos hh hP).ne' (div_pos hw hQ).ne'] at hp
  linarith

theorem typeISecondCPhaseScale_bounds {Y U V P Q C u v : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C)
    (hu : U ≤ u ∧ u ≤ 2 * U) (hv : V ≤ v ∧ v ≤ 2 * V)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))) :
    7 / 10 ≤ typeISecondCPhaseScale Y P Q C u v ∧ typeISecondCPhaseScale Y P Q C u v ≤ 2 := by
  have hu0 := hU.trans_le hu.1
  have hv0 := hV.trans_le hv.1
  have hsU := Real.sqrt_pos.mpr hU
  have hsu := Real.sqrt_pos.mpr hu0
  have hslo := Real.sqrt_le_sqrt hu.1
  have hshi : Real.sqrt u ≤ (10 / 7 : ℝ) * Real.sqrt U := by
    have hh := Real.sq_sqrt hu0.le
    have hH := Real.sq_sqrt hU.le
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg U]
  have he : typeISecondCPhaseScale Y P Q C u v = 2 * V * Real.sqrt U / (Real.sqrt u * v) := by
    unfold typeISecondCPhaseScale
    rw [hscale]
    field_simp
    ring
  rw [he]
  constructor
  · apply (le_div_iff₀ (mul_pos hsu hv0)).mpr
    have hm := mul_le_mul hshi hv.2 hv0.le (by positivity : 0 ≤ (10 / 7 : ℝ) * Real.sqrt U)
    nlinarith
  · apply (div_le_iff₀ (mul_pos hsu hv0)).mpr
    have hm := mul_le_mul hslo hv.1 hV.le hsu.le
    nlinarith

theorem typeISecond_c_profile_dyadic_mellin {Y U V P Q C D ε u v c h w : ℝ}
    (hY : 100 * Real.exp 6 ≤ Y) (hU : 0 < U) (hV : 0 < V)
    (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C)
    (hu : U ≤ u ∧ u ≤ 2 * U) (hv : V ≤ v ∧ v ≤ 2 * V)
    (hc : 0 < c) (hh : P ≤ h ∧ h ≤ 2 * P) (hw : Q ≤ w ∧ w ≤ 2 * Q)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))) :
    DICutoff.schwartzPhi DICutoff.order (c / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (ε * D * h / (v * c)) =
      ∫ s : ℝ, ∫ t : ℝ,
        (geometricMellinPhase (-s) (v / V) *
          geometricMellinPhase (t - s) (typeISecondCPhaseScale Y P Q C u v)) *
          geometricMellinPhase ((s + t) / 2) (h / P) *
          geometricMellinPhase ((t - s) / 2) (w / Q) *
            (typeISecondCSourceTest (ε * D * P / (2 * V * C)) Y hY s t).physical
              (typeISecondPhysicalArgument u v c h w) := by
  have hu0 := hU.trans_le hu.1
  have hv0 := hV.trans_le hv.1
  have hh0 := hP.trans_le hh.1
  have hw0 := hQ.trans_le hw.1
  have hH : 1 ≤ h / P ∧ h / P ≤ 2 := ⟨(le_div_iff₀ hP).mpr (by simpa using hh.1), (div_le_iff₀ hP).mpr hh.2⟩
  have hW : 1 ≤ w / Q ∧ w / Q ≤ 2 := ⟨(le_div_iff₀ hQ).mpr (by simpa using hw.1), (div_le_iff₀ hQ).mpr hw.2⟩
  have hVr : 1 ≤ v / V ∧ v / V ≤ 2 := ⟨(le_div_iff₀ hV).mpr (by simpa using hv.1), (div_le_iff₀ hV).mpr hv.2⟩
  have hX : 0 < typeISecondPhysicalArgument u v c h w := by unfold typeISecondPhysicalArgument; positivity
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  have hK := typeISecondCPhaseScale_bounds hU hV hP hQ hC hu hv hscale
  have hS (hφ : DICutoff.schwartzPhi DICutoff.order (c / C) ≠ 0) : 1 / 2 ≤ c / C ∧ c / C ≤ 5 := by
    apply DICutoff.support_phi_subset DICutoff.order
    intro hz
    exact hφ (by rw [DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
  have hz (hφ : DICutoff.schwartzPhi DICutoff.order (c / C) ≠ 0) :
      -2 ≤ Real.log (2 * (h / P) / ((v / V) * (c / C))) ∧
        Real.log (2 * (h / P) / ((v / V) * (c / C))) ≤ 4 := by
    have hs := hS hφ
    apply typeISecond_log_window (by positivity)
    · apply (le_div_iff₀ (by positivity : 0 < (v / V) * (c / C))).mpr
      have hm := mul_le_mul hVr.2 hs.2 (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    · apply (div_le_iff₀ (by positivity : 0 < (v / V) * (c / C))).mpr
      have hm := mul_le_mul hVr.1 hs.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)
      nlinarith
  have hwindow (hφ : DICutoff.schwartzPhi DICutoff.order (c / C) ≠ 0) :
      -2 ≤ Real.log (Y * typeISecondPhysicalArgument u v c h w) ∧
        Real.log (Y * typeISecondPhysicalArgument u v c h w) ≤ 4 := by
    have hs := hS hφ
    have hprod := typeISecondCPhase_product hP hQ hC hu0 hv0 hc hh0 hw0 (Y := Y)
    have hroot : 1 ≤ Real.sqrt ((h / P) * (w / Q)) ∧ Real.sqrt ((h / P) * (w / Q)) ≤ 2 := by
      constructor
      · simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ (h / P) * (w / Q) by nlinarith)
      · have hm := mul_le_mul hH.2 hW.2 (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
        simpa using Real.sqrt_le_sqrt hm
    have hb := mul_le_mul hK.1 hroot.1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith [hK.1])
    have ht := mul_le_mul hK.2 hroot.2 (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    apply typeISecond_log_window (mul_pos hY0 hX)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (mul_pos hY0 hX).le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (mul_pos hY0 hX).le]
  have he : ε * D * h / (v * c) = (ε * D * P / (2 * V * C)) *
      (2 * (h / P) / ((v / V) * (c / C))) := by field_simp
  rw [he]
  exact typeISecond_c_profile_mellin _ hY (div_pos hh0 hP) (div_pos hw0 hQ)
    (div_pos hv0 hV) (div_pos hc hC) hX
    (typeISecondCPhase_log hY0 hP hQ hC hu0 hv0 hc hh0 hw0) hz hwindow

end

end Erdos287.PairPrimeMoment
