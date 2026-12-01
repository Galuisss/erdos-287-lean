import Erdos287.KuznetsovRadial.SameSignMixedSourceTrace

/-! The complete physical-source/spectral-band interchange for genuine mixed-cusp matrix measures. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

theorem sameSignSource_mixedDiBandPairing_uniform_tail {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y R : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖mixedDiBandPairing w hu hv U I J a b hn0 hm0 (cutoffVolterraSource g hY R) -
      mixedDiBandPairing w hu hv T I J a b hn0 hm0 (cutoffVolterraSource g hY R)‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, cutoffVolterraSource g hY R x ≠ 0 →
      Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  have h₁ := mixedCutoffBandPairing_tendsto w hu hv U I J a b hn0 hm0 hφ (Real.exp_pos _) hcut
  have h₂ := mixedCutoffBandPairing_tendsto w hu hv T I J a b hn0 hm0 hφ (Real.exp_pos _) hcut
  apply le_of_tendsto ((h₁.sub h₂).norm.pow 2)
  filter_upwards [eventually_ge_atTop 1] with D hD
  exact sameSignSource_mixedCutoffBandPairing_uniform_tail w hu hv hT hTU g hY hR hD
    I J a b hP hQ hn0 hm0 hnP hmQ

/-- The matrix spectral integral of the actual source on one genuine surface band. -/
def sameSignSourceMixedMatrixPairing (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
    (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
    (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
    (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) U I (fun n => conj (a n)) hn0))
    (bandCoefficientVector (Nat.mul_pos hu hv) U J (fun m => conj (b m)) hm0)

/-- Uniform regular tails and the actual inverse moments pay for the complete source limit interchange. -/
theorem sameSignSource_mixedMatrixPairing_tendsto_of_source_trace
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ R, 1 ≤ R → Tendsto (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ)
      I J a b hn0 hm0 (cutoffVolterraSource g hY R)) atTop (𝓝 (G R)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => sameSignSourceMixedMatrixPairing w hu hv (j : ℝ) g hY I J a b hn0 hm0)
      atTop (𝓝 L) := by
  let E₁ := (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2
  let tail : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 ∘ cutoffVolterraSource g hY)
    (fun j : ℕ => sameSignSourceMixedMatrixPairing w hu hv (j : ℝ) g hY I J a b hn0 hm0) G L tail 1
  · intro j
    exact sameSignSource_mixed_band_columns_tendsto w hu hv (by positivity : (0 : ℝ) ≤ j)
      g hY I J (fun n => conj (a n)) (fun m => conj (b m)) hn0 hm0
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := sameSignCutoffFifthBudget g hY)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [tail, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk R hR
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact sameSignSource_mixedDiBandPairing_uniform_tail w hu hv (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
