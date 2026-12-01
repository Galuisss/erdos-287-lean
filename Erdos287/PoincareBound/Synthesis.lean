module

public import Erdos287.PoincareBound.Fourier

/-! The geometric synthesis bound for genuine finite Poincaré combinations. -/

@[expose] public section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped ENNReal ComplexConjugate
open scoped Classical

def seriesCombination (N : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (z : UpperHalfPlane) : ℂ := ∑ n ∈ I, a n * series N n (φ n) z

theorem seedCombination_continuous (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (hφ : ∀ n ∈ I, Continuous (φ n)) : Continuous (seedCombination I a φ) :=
  continuous_finsetSum I (fun n hn => continuous_const.mul (seed_continuous n (hφ n hn)))

theorem seedCombination_heightSupport (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    {b B : ℝ} (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B)
    (z : UpperHalfPlane) (hz : seedCombination I a φ z ≠ 0) : b ≤ z.im ∧ z.im ≤ B := by
  obtain ⟨n, hn, hterm⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hφnz : φ n z.im ≠ 0 := by
    intro hzero
    exact hterm (by simp only [seed, hzero, zero_mul, mul_zero])
  exact hcut n hn z.im hφnz

theorem seedCombination_periodic {N : ℕ} (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (g : effectiveInfinity N) (z : UpperHalfPlane) :
    seedCombination I a φ (g • z) = seedCombination I a φ z := by
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
  unfold seedCombination
  apply sum_congr rfl
  intro n hn
  rw [hk, seed_translate]

theorem seriesCombination_eq_periodization {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    seriesCombination N I a φ z = periodization N (seedCombination I a φ) z := by
  symm
  unfold periodization seedCombination
  have ht (q : CuspCoset N) (n : ℤ) :
      seed n (φ n) (cuspRepresentative q • z) = term n (φ n) q z := by
    rw [cuspRepresentative_smul, term_representative]
  simp_rw [ht]
  rw [Summable.tsum_finsetSum (s := I) (fun n hn =>
    (summable_term hN n (φ n) hb (hcut n hn) z).mul_left (a n))]
  simp_rw [tsum_mul_left]
  rfl

theorem integrableOn_standardStrip_of_heightSupport {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    IntegrableOn F standardStrip := by
  have hbox : IntegrableOn F (heightBox b B) :=
    hF.continuousOn.integrableOn_compact (isCompact_heightBox hb B)
  apply hbox.of_forall_sdiff_eq_zero measurableSet_standardStrip
  intro z hz
  by_contra hne
  exact hz.2 ⟨⟨hz.1.1, hz.1.2.le⟩, hcut z hne⟩

theorem integrableOn_seedCombination_sq (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (hφ : ∀ n ∈ I, Continuous (φ n)) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => ((‖seedCombination I a φ z‖ ^ 2 : ℝ) : ℂ)) standardStrip := by
  apply integrableOn_standardStrip_of_heightSupport
    (Complex.continuous_ofReal.comp ((seedCombination_continuous I a φ hφ).norm.pow 2)) hb
  intro z hz
  apply seedCombination_heightSupport I a φ hcut z
  intro hzero
  apply hz
  change ((‖seedCombination I a φ z‖ ^ 2 : ℝ) : ℂ) = 0
  simp [hzero]

theorem integrableOn_seriesCombination_sq {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => ‖seriesCombination N I a φ z‖ ^ 2) (congruenceDomain N) := by
  have hm : MemLp (seriesCombination N I a φ) 2 (volume.restrict (congruenceDomain N)) :=
    memLp_finsetSum I (fun n hn =>
      (memLp_series_fundamentalDomain hN n (hφ n hn) hb (hcut n hn)).const_mul (a n))
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem seriesCombination_integral_norm_sq_le {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in congruenceDomain N, ‖seriesCombination N I a φ z‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in standardStrip, ‖seedCombination I a φ z‖ ^ 2 := by
  have hseedc := seedCombination_continuous I a φ hφ
  have hs := periodization_lintegral_sq_le hN hseedc.measurable
    (seedCombination_periodic I a φ) hb (fun z hz => (seedCombination_heightSupport I a φ hcut z hz).1)
  have hpeq : periodization N (seedCombination I a φ) = seriesCombination N I a φ :=
    funext (fun z => (seriesCombination_eq_periodization hN I a φ hb
      (fun n hn y hy => (hcut n hn y hy).1) z).symm)
  rw [hpeq] at hs
  have hleft := integrableOn_seriesCombination_sq hN I a φ hφ hb hcut
  have hright : IntegrableOn (fun z => ‖seedCombination I a φ z‖ ^ 2) standardStrip := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
      (integrableOn_seedCombination_sq I a φ hφ hb hcut).re
  rw [← ofReal_integral_eq_lintegral_ofReal hleft (Filter.Eventually.of_forall (fun z => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hright (Filter.Eventually.of_forall (fun z => sq_nonneg _))] at hs
  have hK : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hK] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (integral_nonneg (fun z => sq_nonneg _)))).mp hs

theorem seedCombination_integral_norm_sq (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    (hφ : ∀ n ∈ I, Continuous (φ n)) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, ‖seedCombination I a φ z‖ ^ 2) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  rw [integral_standardStrip_eq_iterated (integrableOn_seedCombination_sq I a φ hφ hb hcut)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [integral_smul, integral_complex_ofReal, integral_seedCombination_horizontal_sq I a φ hy]
  simp only [Complex.real_smul, Complex.ofReal_mul]

theorem seriesCombination_synthesis_bound {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in congruenceDomain N, ‖seriesCombination N I a φ z‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2) := by
  rw [← seedCombination_integral_norm_sq I a φ hφ hb hcut]
  exact seriesCombination_integral_norm_sq_le hN I a φ hφ hb hcut

end

end Erdos287.PoincareBound
