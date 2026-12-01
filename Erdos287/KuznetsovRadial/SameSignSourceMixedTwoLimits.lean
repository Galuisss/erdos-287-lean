import Erdos287.KuznetsovRadial.SameSignSourceCutoffTail
import Erdos287.KuznetsovRadial.MixedSingletonLimits

/-! The genuine same-sign inverse sources admit the full Watson/band limit interchange. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

theorem sameSignSource_mixedDiBandPairing_tendsto_of_cutoff_trace
    {Y sourceR : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ sourceR)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR) D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) atTop (𝓝 L) := by
  let E₁ := (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  have hR0 : 0 < sourceR := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, (cutoffVolterraSource g hY sourceR) x ≠ 0 → Real.exp (-2 * sourceR) ≤ x ∧ x ≤ Real.exp (2 * sourceR) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR))
    (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 (cutoffVolterraSource g hY sourceR)) G L R 1
  · intro j
    exact mixedCutoffBandPairing_tendsto w hu hv (j : ℝ) I J a b hn0 hm0 hφ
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
    exact sameSignSource_mixedCutoffBandPairing_uniform_tail w hu hv (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR hD I J a b hP hQ hn0 hm0 hnP hmQ


theorem sameSignSource_mixed_singleton_di_tendsto_of_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y sourceR : ℝ} (g : LogTest Y) (hY : 0 < Y) (hR : 1 ≤ sourceR) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) (cutoffVolterraSource g hY sourceR) D)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) (cutoffVolterraSource g hY sourceR))
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 L) := by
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
  have hh := sameSignSource_mixedDiBandPairing_tendsto_of_cutoff_trace w hu hv g hY hR {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [mixedCutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [mixedDiBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh


end

end Erdos287.KuznetsovRadial
