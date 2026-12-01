import Erdos287.KuznetsovRadial.SameSignSonineBounds
import Erdos287.KuznetsovRadial.SameSignSonineBeta

/-! The native entire radial Sonine convolution, with its full absolute double series. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open Finset.HasAntidiagonal
open scoped Topology BigOperators

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def sonineAddTerm (z w : ℂ) (q : ℕ × ℕ) : ℂ :=
  z ^ q.1 * w ^ q.2 /
    ((q.1.factorial : ℂ) * (q.2.factorial : ℂ) * ((q.1 + q.2).factorial : ℂ))

def sonineAddMajorant (z w : ℂ) (q : ℕ × ℕ) : ℝ :=
  (‖z‖ ^ q.1 / (q.1.factorial : ℝ)) * (‖w‖ ^ q.2 / (q.2.factorial : ℝ))

lemma summable_sonineAddMajorant (z w : ℂ) : Summable (sonineAddMajorant z w) := by
  have hz := Real.summable_pow_div_factorial ‖z‖
  have hw := Real.summable_pow_div_factorial ‖w‖
  change Summable (fun q : ℕ × ℕ =>
    (‖z‖ ^ q.1 / (q.1.factorial : ℝ)) * (‖w‖ ^ q.2 / (q.2.factorial : ℝ)))
  apply (summable_prod_of_nonneg (fun q => by positivity)).mpr
  constructor
  · intro j
    change Summable (fun k : ℕ => (‖z‖ ^ j / (j.factorial : ℝ)) *
      (‖w‖ ^ k / (k.factorial : ℝ)))
    exact hw.mul_left _
  · simp_rw [tsum_mul_left]
    exact hz.mul_right _

lemma norm_sonineAddTerm_le (z w : ℂ) (q : ℕ × ℕ) :
    ‖sonineAddTerm z w q‖ ≤ sonineAddMajorant z w q := by
  have hf : (1 : ℝ) ≤ ((q.1 + q.2).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (q.1 + q.2))
  rw [sonineAddTerm, norm_div, norm_mul, norm_pow, norm_pow,
    norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ = sonineAddMajorant z w q / ((q.1 + q.2).factorial : ℝ) := by
      unfold sonineAddMajorant
      field_simp
    _ ≤ _ := div_le_self (by unfold sonineAddMajorant; positivity) hf

lemma summable_norm_sonineAddTerm (z w : ℂ) :
    Summable (fun q : ℕ × ℕ => ‖sonineAddTerm z w q‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_sonineAddTerm_le z w)
    (summable_sonineAddMajorant z w)

lemma sum_antidiagonal_sonineAddTerm (z w : ℂ) (n : ℕ) :
    (∑ q ∈ antidiagonal n, sonineAddTerm z w q) = natBesselSeriesTerm 0 n (z + w) := by
  have hb := (Commute.all z w).add_pow' n
  simp only [nsmul_eq_mul] at hb
  calc
    _ = (1 / ((n.factorial : ℂ) * (n.factorial : ℂ))) *
        ∑ q ∈ antidiagonal n, (n.choose q.1 : ℂ) * (z ^ q.1 * w ^ q.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hqn : q.1 + q.2 = n := mem_antidiagonal.mp hq
      rw [← hqn, ← factorial_ratio_eq_choose]
      unfold sonineAddTerm
      have hn : ((q.1 + q.2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
    _ = _ := by rw [← hb]; simp only [natBesselSeriesTerm, Nat.zero_add]; ring

lemma besselSeries_zero_add_eq_tsum (z w : ℂ) :
    besselSeries 0 (z + w) = ∑' q : ℕ × ℕ, sonineAddTerm z w q := by
  rw [← tsum_antidiagonal_eq_prod (summable_norm_sonineAddTerm z w).of_norm]
  simp_rw [sum_antidiagonal_sonineAddTerm]
  rfl

lemma sonineAddTerm_tsum_split (z w : ℂ) :
    (∑' q : ℕ × ℕ, sonineAddTerm z w q) = besselSeries 0 z +
      ∑' q : ℕ × ℕ, sonineAddTerm z w (q.1, q.2 + 1) := by
  have hf := (summable_norm_sonineAddTerm z w).of_norm
  have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1, q.2 + 1)) := by
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2)
  have ht : Summable (fun q : ℕ × ℕ => sonineAddTerm z w (q.1, q.2 + 1)) :=
    hf.comp_injective hinj
  have hz : Summable (fun j : ℕ => sonineAddTerm z w (j, 0)) :=
    hf.comp_injective (fun a b h => (Prod.mk.inj h).1)
  have he (j : ℕ) : (∑' k : ℕ, sonineAddTerm z w (j, k)) =
      sonineAddTerm z w (j, 0) + ∑' k : ℕ, sonineAddTerm z w (j, k + 1) := by
    simpa only [Finset.sum_range_one] using ((hf.prod_factor j).sum_add_tsum_nat_add 1).symm
  rw [hf.tsum_prod]
  simp_rw [he]
  rw [hz.tsum_add ht.prod, ← ht.tsum_prod]
  congr 1
  apply tsum_congr
  intro j
  simp only [sonineAddTerm, natBesselSeriesTerm, pow_zero, mul_one, Nat.add_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.zero_add]

def sonineConvolutionTerm (z w : ℂ) (q : ℕ × ℕ) (t : ℝ) : ℂ :=
  natBesselSeriesTerm 0 q.1 (z * (t : ℂ)) *
    natBesselSeriesTerm 1 q.2 (w * (1 - (t : ℂ)))

lemma norm_sonineConvolutionTerm_le (z w : ℂ) {t : ℝ} (ht : t ∈ Icc 0 1) (q : ℕ × ℕ) :
    ‖sonineConvolutionTerm z w q t‖ ≤ sonineAddMajorant z w q := by
  have htN : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
  have huN : ‖1 - (t : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [ht.1]
  have hz : ‖z * (t : ℂ)‖ ≤ ‖z‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) htN
  have hw : ‖w * (1 - (t : ℂ))‖ ≤ ‖w‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) huN
  exact (norm_mul _ _).trans_le (mul_le_mul
    (norm_natBesselSeriesTerm_le 0 q.1 (norm_nonneg _) hz)
    (norm_natBesselSeriesTerm_le 1 q.2 (norm_nonneg _) hw) (norm_nonneg _) (by positivity))

lemma integrable_sonineConvolutionTerm (z w : ℂ) (q : ℕ × ℕ) :
    IntegrableOn (sonineConvolutionTerm z w q) (Ioc 0 1) := by
  have hc : Continuous (sonineConvolutionTerm z w q) := by
    unfold sonineConvolutionTerm natBesselSeriesTerm
    fun_prop
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma summable_integral_norm_sonineConvolutionTerm (z w : ℂ) :
    Summable (fun q : ℕ × ℕ => ∫ t : ℝ in Ioc 0 1, ‖sonineConvolutionTerm z w q t‖) := by
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
    (summable_sonineAddMajorant z w)
  intro q
  calc
    _ ≤ ∫ _t : ℝ in Ioc 0 1, sonineAddMajorant z w q :=
      integral_mono_ae (integrable_sonineConvolutionTerm z w q).norm (integrableOn_const (by simp))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact norm_sonineConvolutionTerm_le z w ⟨ht.1.le, ht.2⟩ q)
    _ = _ := by simp

lemma integral_sonineConvolutionTerm (z w : ℂ) (q : ℕ × ℕ) :
    w * (∫ t : ℝ in 0..1, sonineConvolutionTerm z w q t) =
      sonineAddTerm z w (q.1, q.2 + 1) := by
  have he : sonineConvolutionTerm z w q = fun t : ℝ =>
      (z ^ q.1 * w ^ q.2 /
        ((q.1.factorial : ℂ) * (q.1.factorial : ℂ) *
          (q.2.factorial : ℂ) * ((q.2 + 1).factorial : ℂ))) *
        ((t : ℂ) ^ q.1 * (1 - (t : ℂ)) ^ q.2) := by
    funext t
    simp only [sonineConvolutionTerm, natBesselSeriesTerm, Nat.zero_add, Nat.add_comm 1 q.2, mul_pow]
    ring
  rw [he, intervalIntegral.integral_const_mul, integral_pow_one_sub_pow_complex,
    sonineAddTerm]
  have hj : (q.1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : (q.2.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show q.1 + (q.2 + 1) = q.1 + q.2 + 1 by omega, pow_succ]
  field_simp
  <;> ring

/-- The actual entire native radial Sonine addition formula. -/
theorem besselSeries_zero_add_sonine (z w : ℂ) :
    besselSeries 0 (z + w) = besselSeries 0 z +
      w * ∫ t : ℝ in 0..1, besselSeries 0 (z * (t : ℂ)) *
        besselSeries 1 (w * (1 - (t : ℂ))) := by
  have he {t : ℝ} (ht : t ∈ Icc 0 1) :
      (∑' q : ℕ × ℕ, sonineConvolutionTerm z w q t) =
        besselSeries 0 (z * (t : ℂ)) * besselSeries 1 (w * (1 - (t : ℂ))) := by
    have hs : Summable (fun q => ‖sonineConvolutionTerm z w q t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_sonineConvolutionTerm_le z w ht)
        (summable_sonineAddMajorant z w)
    exact ((summable_besselSeries 0 _).tsum_mul_tsum (summable_besselSeries 1 _) hs.of_norm).symm
  have hi : (∫ t : ℝ in 0..1, besselSeries 0 (z * (t : ℂ)) *
      besselSeries 1 (w * (1 - (t : ℂ)))) =
        ∑' q : ℕ × ℕ, ∫ t : ℝ in 0..1, sonineConvolutionTerm z w q t := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_tsum_of_summable_integral_norm (integrable_sonineConvolutionTerm z w)
      (summable_integral_norm_sonineConvolutionTerm z w)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (he ⟨ht.1.le, ht.2⟩).symm
  rw [besselSeries_zero_add_eq_tsum, sonineAddTerm_tsum_split, hi, ← tsum_mul_left]
  congr 1
  exact tsum_congr (fun q => (integral_sonineConvolutionTerm z w q).symm)

end

end Erdos287.KuznetsovRadial
