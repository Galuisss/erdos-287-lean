import Erdos287.KuznetsovRadial.SameSignKleinGordonSeries

/-! Actual jointly absolutely convergent native Sonine cosine–Bessel source series. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def sonineJointTerm (d p s : ℝ) (q : ℕ × ℕ) (r : ℝ) : ℂ :=
  ((-1 : ℂ) ^ q.1 * (((d * r : ℝ) : ℂ)) ^ (2 * q.1) / ((2 * q.1).factorial : ℂ)) *
    natBesselSeriesTerm 1 q.2 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)

def sonineJointMajorant (d p s : ℝ) (q : ℕ × ℕ) : ℝ :=
  ((|d| * s) ^ (2 * q.1) / ((2 * q.1).factorial : ℝ)) *
    ((p ^ 2 * s ^ 2 / 4) ^ q.2 / (q.2.factorial : ℝ))

lemma norm_sonineJointTerm_le (d p : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc 0 s) (q : ℕ × ℕ) :
    ‖sonineJointTerm d p s q r‖ ≤ sonineJointMajorant d p s q := by
  have ha : 0 ≤ s ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have harg : ‖((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)‖ ≤ p ^ 2 * s ^ 2 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg p, sq_nonneg r, mul_nonneg (sq_nonneg p) (sq_nonneg r)]
  have hB := norm_natBesselSeriesTerm_le 1 q.2 (by positivity : 0 ≤ p ^ 2 * s ^ 2 / 4) harg
  have hA : ‖(-1 : ℂ) ^ q.1 * (((d * r : ℝ) : ℂ)) ^ (2 * q.1) / ((2 * q.1).factorial : ℂ)‖ ≤
      (|d| * s) ^ (2 * q.1) / ((2 * q.1).factorial : ℝ) := by
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, abs_mul, abs_of_nonneg hr.1]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (abs_nonneg d) hr.1) (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg d)) _) (by positivity)
  rw [sonineJointTerm, norm_mul]
  exact mul_le_mul hA hB (norm_nonneg _) (by positivity)

theorem summable_sonineJointMajorant (d p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Summable (sonineJointMajorant d p s) := by
  have hA := (Real.summable_pow_div_factorial (|d| * s)).comp_injective
    (by intro a b h; change 2 * a = 2 * b at h; omega)
  have hB := Real.summable_pow_div_factorial (p ^ 2 * s ^ 2 / 4)
  change Summable (fun q : ℕ × ℕ =>
    ((|d| * s) ^ (2 * q.1) / ((2 * q.1).factorial : ℝ)) *
      ((p ^ 2 * s ^ 2 / 4) ^ q.2 / (q.2.factorial : ℝ)))
  apply (summable_prod_of_nonneg (fun q => by positivity)).mpr
  constructor
  · intro j
    change Summable (fun k : ℕ => ((|d| * s) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
      ((p ^ 2 * s ^ 2 / 4) ^ k / (k.factorial : ℝ)))
    exact hB.mul_left _
  · simp_rw [tsum_mul_left]
    exact hA.mul_right _

lemma integrable_sonineJointTerm (d p s : ℝ) (q : ℕ × ℕ) :
    IntegrableOn (sonineJointTerm d p s q) (Ioc 0 s) := by
  have hc : Continuous (sonineJointTerm d p s q) := by
    unfold sonineJointTerm natBesselSeriesTerm
    fun_prop
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem summable_integral_norm_sonineJointTerm (d p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun q : ℕ × ℕ => ∫ r : ℝ in Ioc 0 s, ‖sonineJointTerm d p s q r‖) := by
  apply Summable.of_nonneg_of_le (fun q => integral_nonneg (fun r => norm_nonneg _)) _
    ((summable_sonineJointMajorant d p hs).mul_left s)
  intro q
  calc
    _ ≤ ∫ _r : ℝ in Ioc 0 s, sonineJointMajorant d p s q :=
      integral_mono_ae (integrable_sonineJointTerm d p s q).norm (integrableOn_const (by simp))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact norm_sonineJointTerm_le d p hs ⟨hr.1.le, hr.2⟩ q)
    _ = _ := by simp only [setIntegral_const, Real.volume_real_Ioc_of_le hs, sub_zero, smul_eq_mul]

lemma tsum_sonineJointTerm (d p : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc 0 s) :
    (∑' q : ℕ × ℕ, sonineJointTerm d p s q r) =
      Complex.cos (((d * r : ℝ) : ℂ)) * besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ) := by
  have hnorm : Summable (fun q : ℕ × ℕ => ‖sonineJointTerm d p s q r‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_sonineJointTerm_le d p hs hr)
      (summable_sonineJointMajorant d p hs)
  have hh := (Complex.hasSum_cos (((d * r : ℝ) : ℂ))).summable.tsum_mul_tsum
    (summable_besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)) hnorm.of_norm
  rw [(Complex.hasSum_cos (((d * r : ℝ) : ℂ))).tsum_eq] at hh
  exact hh.symm

/-- The actual finite Sonine source integral equals its jointly absolutely convergent Taylor integral. -/
theorem integral_sonine_eq_tsum (d p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ r : ℝ in 0..s, Complex.cos (((d * r : ℝ) : ℂ)) *
      besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)) =
      ∑' q : ℕ × ℕ, ∫ r : ℝ in 0..s, sonineJointTerm d p s q r := by
  simp_rw [intervalIntegral.integral_of_le hs]
  rw [integral_tsum_of_summable_integral_norm (integrable_sonineJointTerm d p s)
    (summable_integral_norm_sonineJointTerm d p hs)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (tsum_sonineJointTerm d p hs ⟨hr.1.le, hr.2⟩).symm

end

end Erdos287.KuznetsovRadial
