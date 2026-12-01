module

public import Erdos287.SpectralGap.CuspCharts

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise MatrixGroups ENNReal

noncomputable section

lemma widthDilation_re {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    (widthDilation hN • z).re = (N : ℝ) * z.re := by
  have hh := congrArg Complex.re (coe_widthDilation_smul hN z)
  simpa only [UpperHalfPlane.coe_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using hh

lemma widthDilation_im {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    (widthDilation hN • z).im = (N : ℝ) * z.im := by
  have hh := congrArg Complex.im (coe_widthDilation_smul hN z)
  simpa only [UpperHalfPlane.coe_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] using hh

def stripShift (j : ℕ) : effectiveModular := effectiveProjection (ModularGroup.T ^ (j : ℤ))

lemma widthDilation_highStrip_subset {N : ℕ} (hN : 0 < N) (b : ℝ) :
    widthDilation hN • highStrip b ⊆
      ⋃ j : Fin N, stripShift j • highStrip ((N : ℝ) * b) := by
  rintro _ ⟨z, hz, rfl⟩
  let w := widthDilation hN • z
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hw0 : 0 ≤ w.re := by dsimp only [w]; rw [widthDilation_re]; exact mul_nonneg hNR.le hz.1.1
  have hwN : w.re < N := by
    dsimp only [w]
    rw [widthDilation_re]
    nlinarith [hz.1.2]
  let j := Nat.floor w.re
  have hjN : j < N := (Nat.floor_lt hw0).mpr hwN
  have hjle : (j : ℝ) ≤ w.re := Nat.floor_le hw0
  have hjlt : w.re < (j : ℝ) + 1 := Nat.lt_floor_add_one w.re
  let v := (-(j : ℝ)) +ᵥ w
  have hv : v ∈ highStrip ((N : ℝ) * b) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 ≤ (-(j : ℝ)) + w.re
      linarith
    · change (-(j : ℝ)) + w.re < 1
      linarith
    · change (N : ℝ) * b ≤ v.im
      rw [UpperHalfPlane.vadd_im]
      dsimp only [w]
      rw [widthDilation_im]
      exact mul_le_mul_of_nonneg_left hz.2 hNR.le
  refine mem_iUnion.mpr ⟨⟨j, hjN⟩, v, hv, ?_⟩
  change stripShift j • v = w
  rw [stripShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul]
  apply UpperHalfPlane.ext
  simp only [v, UpperHalfPlane.coe_vadd, Complex.ofReal_neg, Complex.ofReal_intCast,
    Int.cast_natCast]
  push_cast
  ring

/-- Actual normalized width-one cusp packing at every modular cusp, obtained by a concrete
finite cover of the dilated strip. -/
theorem normalized_modular_chart_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (g : effectiveModular) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, F (g • (widthDilation hN • z))) ≤
      (N : ℝ≥0∞) * (ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in congruenceDomain N, F z) := by
  have hNb : 0 < (N : ℝ) * b := mul_pos (by exact_mod_cast hN) hb
  calc
    _ = ∫⁻ z in widthDilation hN • highStrip b, F (g • z) := by
      have hh := (widthDilation_measurePreserving hN).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => F (g • z)) (highStrip b)
      rwa [Set.image_smul] at hh
    _ ≤ ∫⁻ z in ⋃ j : Fin N, stripShift j • highStrip ((N : ℝ) * b), F (g • z) :=
      lintegral_mono_set (widthDilation_highStrip_subset hN b)
    _ ≤ ∑' j : Fin N, ∫⁻ z in stripShift j • highStrip ((N : ℝ) * b), F (g • z) :=
      lintegral_iUnion_le _ _
    _ = ∑' j : Fin N, ∫⁻ z in highStrip ((N : ℝ) * b), F ((g * stripShift j) • z) := by
      apply tsum_congr
      intro j
      have hh := (effective_measurePreserving (stripShift j)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => F (g • z)) (highStrip ((N : ℝ) * b))
      rw [Set.image_smul] at hh
      simpa only [mul_smul] using hh.symm
    _ ≤ ∑' _j : Fin N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in congruenceDomain N, F z := ENNReal.tsum_le_tsum
      (fun j => modular_chart_lintegral_highStrip_le F hF hinv (g * stripShift j) hNb)
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end Erdos287.SpectralGap
