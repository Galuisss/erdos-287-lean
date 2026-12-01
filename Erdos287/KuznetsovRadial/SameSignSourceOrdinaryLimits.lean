import Erdos287.KuznetsovRadial.SameSignSourceOrdinaryTail
import Erdos287.KuznetsovRadial.SameSignSourceRadialCutoff
import Erdos287.KuznetsovRadial.OrdinarySingletonLimits

/-! Complete ordinary-cusp physical-source and spectral-band limit interchanges. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem sameSignSource_diBandPairing_tendsto_of_cutoff_trace {N : ℕ} (hN : 0 < N)
    {Y sourceR : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ sourceR)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR) D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) atTop (𝓝 L) := by
  let E₁ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  have hR0 : 0 < sourceR := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY sourceR) x ≠ 0 → Real.exp (-2 * sourceR) ≤ x ∧ x ≤ Real.exp (2 * sourceR) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR))
    (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) G L R 1
  · intro j
    exact cutoffBandPairing_tendsto hN (j : ℝ) I J a b hn0 hm0 hφ
      (Real.exp_pos _) hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := sameSignCutoffFifthBudget g hY)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact sameSignSource_cutoffBandPairing_uniform_tail hN (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR hD I J a b hP hQ hn0 hm0 hnP hmQ


theorem sameSignSource_ordinary_singleton_di_tendsto_of_cutoff_trace {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y sourceR : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ sourceR) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) (cutoffVolterraSource g hY sourceR) D)
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) (cutoffVolterraSource g hY sourceR))
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := sameSignSource_diBandPairing_tendsto_of_cutoff_trace hN g hY hR {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [cutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [diBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh


theorem sameSignSource_diBandPairing_uniform_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y R : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ R)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖diBandPairing hN U I J a b hn0 hm0 (cutoffVolterraSource g hY R) -
      diBandPairing hN T I J a b hn0 hm0 (cutoffVolterraSource g hY R)‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, cutoffVolterraSource g hY R x ≠ 0 →
      Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  have h₁ := cutoffBandPairing_tendsto hN U I J a b hn0 hm0 hφ (Real.exp_pos _) hcut
  have h₂ := cutoffBandPairing_tendsto hN T I J a b hn0 hm0 hφ (Real.exp_pos _) hcut
  apply le_of_tendsto ((h₁.sub h₂).norm.pow 2)
  filter_upwards [eventually_ge_atTop 1] with D hD
  exact sameSignSource_cutoffBandPairing_uniform_tail hN hT hTU g hY hR hD
    I J a b hP hQ hn0 hm0 hnP hmQ

/-- The matrix spectral integral of the actual source on one genuine surface band. -/
def sameSignSourceOrdinaryMatrixPairing {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U)
    (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
    (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
    (bandCoefficientVector hN U J (fun m => conj (b m)) hm0)

/-- Uniform regular tails and the actual inverse moments pay for the complete source limit interchange. -/
theorem sameSignSource_ordinaryMatrixPairing_tendsto_of_source_trace {N : ℕ} (hN : 0 < N)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ R, 1 ≤ R → Tendsto (fun j : ℕ => diBandPairing hN (j : ℝ)
      I J a b hn0 hm0 (cutoffVolterraSource g hY R)) atTop (𝓝 (G R)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => sameSignSourceOrdinaryMatrixPairing hN (j : ℝ) g hY I J a b hn0 hm0)
      atTop (𝓝 L) := by
  let E₁ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let tail : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 ∘ cutoffVolterraSource g hY)
    (fun j : ℕ => sameSignSourceOrdinaryMatrixPairing hN (j : ℝ) g hY I J a b hn0 hm0) G L tail 1
  · intro j
    exact sameSignSource_band_columns_tendsto hN (by positivity : (0 : ℝ) ≤ j)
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
    exact sameSignSource_diBandPairing_uniform_tail hN (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR I J a b hP hQ hn0 hm0 hnP hmQ


end

end Erdos287.KuznetsovRadial
