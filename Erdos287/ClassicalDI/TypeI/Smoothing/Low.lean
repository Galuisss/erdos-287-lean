import Erdos287.ClassicalDI.TypeI.Smoothing.Truncation
import Erdos287.ClassicalDI.TypeI.LowHeight

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

def firstSchwartzNonzero (ψ : 𝓢(ℝ, ℂ)) (q c : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else unitSingleSchwartzFrequency ψ q c V β h

theorem schwartzFourier_square_majorant (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) (hj : 2 ≤ j)
    {q : ℝ} (hq : 0 < q) (h : ℤ) (hh : h ≠ 0) :
    ‖𝓕 ψ ((h : ℝ) / q)‖ ≤
      (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * q ^ j * ((h : ℝ) ^ 2)⁻¹ := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have hab : 1 ≤ |(h : ℝ)| := by
    have hz : (1 : ℤ) ≤ |h| := by have := abs_pos.mpr hh; omega
    exact_mod_cast hz
  have hf := schwartz_fourier_decay ψ j (div_ne_zero hh0 hq.ne')
  rw [abs_div, abs_of_pos hq, div_pow] at hf
  calc
    _ ≤ (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * q ^ j * (|(h : ℝ)|⁻¹) ^ j := by
      convert hf using 1
      rw [inv_pow]
      field_simp [abs_ne_zero.mpr hh0, hq.ne']
    _ ≤ (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * q ^ j * (|(h : ℝ)|⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hab) hj) (by positivity)
    _ = _ := by rw [inv_pow, sq_abs]

theorem firstSchwartzNonzero_square_majorant (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) (hj : 2 ≤ j)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :
    ‖firstSchwartzNonzero ψ q c V β h‖ ≤
      (2 * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * (q : ℝ) ^ j *
        (∑ v ∈ V, ‖β v‖)) * ((h : ℝ) ^ 2)⁻¹ := by
  by_cases hh : h = 0
  · simp [firstSchwartzNonzero, hh]
  · have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    rw [firstSchwartzNonzero, if_neg hh, unitSingleSchwartzFrequency,
      norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hf : (q : ℝ)⁻¹ * ‖𝓕 ψ ((h : ℝ) / q)‖ ≤ (q : ℝ)⁻¹ *
        ((∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * (q : ℝ) ^ j * ((h : ℝ) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (schwartzFourier_square_majorant ψ j hj hq h hh) (by positivity)
    have hb := mul_le_mul hf
      (Dispersion.unitSingleCompletedRoot_norm_bound q c V β h) (norm_nonneg _) (by positivity)
    apply hb.trans_eq
    field_simp

theorem firstSchwartzNonzero_summable_norm (ψ : 𝓢(ℝ, ℂ))
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (fun h : ℤ => ‖firstSchwartzNonzero ψ q c V β h‖) := by
  have hs : Summable (fun h : ℤ => ((h : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (firstSchwartzNonzero_square_majorant ψ 2 le_rfl q c V β) (hs.mul_left _)

theorem firstSchwartzNonzero_tsum_norm (ψ : 𝓢(ℝ, ℂ)) (j : ℕ) (hj : 2 ≤ j)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ) :
    (∑' h : ℤ, ‖firstSchwartzNonzero ψ q c V β h‖) ≤
      8 * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * (q : ℝ) ^ j * ∑ v ∈ V, ‖β v‖ := by
  have hs : Summable (fun h : ℤ => ((h : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))
  calc
    _ ≤ ∑' h : ℤ, (2 * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * (q : ℝ) ^ j *
        (∑ v ∈ V, ‖β v‖)) * ((h : ℝ) ^ 2)⁻¹ :=
      (firstSchwartzNonzero_summable_norm ψ q c V β).tsum_le_tsum
        (firstSchwartzNonzero_square_majorant ψ j hj q c V β) (hs.mul_left _)
    _ = (2 * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * (q : ℝ) ^ j *
        (∑ v ∈ V, ‖β v‖)) * ∑' h : ℤ, ((h : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ (2 * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) * (q : ℝ) ^ j *
        (∑ v ∈ V, ‖β v‖)) * 4 :=
      mul_le_mul_of_nonneg_left FirstPoisson.square_reciprocal_sum_le_four (by positivity)
    _ = _ := by ring

theorem typeIJointSchwartz_order_l1_M0 {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (a : ℕ) (ha : a ≤ DICutoff.order) (j i : ℕ)
    (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (X Z v : ℝ) (hMv : (M : ℝ) * |v| ≤ Y) :
    (M : ℝ) ^ a *
      (∫ u : ℝ, ‖iteratedDeriv a (typeIJointSchwartz DICutoff.order
        (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
        j i (M - 1) (2 * M - 1) (by omega) X Z v : ℝ → ℂ) u‖) ≤
      M * N ^ ((a : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hwM := typeILongWidth_pos hN0 (show 0 < M by omega)
  let ψ := typeIJointSchwartz DICutoff.order hwM (typeILongWidth N Y) j i
    (M - 1) (2 * M - 1) (by omega) X Z v
  have hint := (schwartz_iteratedDeriv_integrable ψ a).norm.const_mul ((M : ℝ) ^ a)
  have hz : ∀ u : ℝ, u ∉ Set.Icc ((M - 1 : ℕ) : ℝ) ((2 * M - 1 : ℕ) : ℝ) →
      (M : ℝ) ^ a * ‖iteratedDeriv a (ψ : ℝ → ℂ) u‖ = 0 := by
    intro u hu
    rw [typeIJointSchwartz_derivative_zero_outside _ _ hwM _ _ _ _ _ (by omega) _ _ _ _ hu, norm_zero, mul_zero]
  have hlen : ((2 * M - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ) = M := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Set.Icc ((M - 1 : ℕ) : ℝ) ((2 * M - 1 : ℕ) : ℝ),
        N ^ ((a : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
      apply setIntegral_mono_on hint.integrableOn (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro u hu
      exact typeIJointSchwartz_high_derivative_M26 (Threshold.legacy_quarter_le hN) M Y hM hY a ha
        j i (M - 1) (2 * M - 1) le_rfl hR X Z v u hMv
    _ = _ := by simp [Real.volume_Icc, hlen]

theorem joint_low_height_derivative_payment {N M q A : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hder : M ^ (1000 : ℕ) * A ≤ M * N ^ (1000 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18))
    (hheight : q / M ≤ N ^ (-(99 / 10000 : ℝ))) :
    8 * A * q ^ (1000 : ℕ) ≤ M * N ^ (-9 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have h8 : (8 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN)
      (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  have hmul := mul_le_mul_of_nonneg_right hder (pow_nonneg (div_nonneg hq hM.le) (1000 : ℕ))
  have heq : M ^ (1000 : ℕ) * A * (q / M) ^ (1000 : ℕ) = A * q ^ (1000 : ℕ) := by
    rw [div_pow]
    field_simp
  rw [heq] at hmul
  calc
    _ ≤ 8 * (M * N ^ (1000 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
        (N ^ (-(99 / 10000 : ℝ))) ^ (1000 : ℕ)) := by
      have hh : M * N ^ (1000 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) * (q / M) ^ (1000 : ℕ) ≤
          M * N ^ (1000 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
            (N ^ (-(99 / 10000 : ℝ))) ^ (1000 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hq hM.le) hheight 1000) (by positivity)
      have hb := mul_le_mul_of_nonneg_left (hmul.trans hh) (show (0 : ℝ) ≤ 8 by norm_num)
      convert hb using 1 <;> ring
    _ ≤ M * (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1000 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
        (N ^ (-(99 / 10000 : ℝ))) ^ (1000 : ℕ)) := by
      convert mul_le_mul_of_nonneg_right h8
        (show 0 ≤ M * N ^ (1000 * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) *
          (N ^ (-(99 / 10000 : ℝ))) ^ (1000 : ℕ) by positivity) using 1 <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      norm_num [typeISmoothingExponent]

theorem actualFirstSchwartzPoisson_joint_low_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (X Z : ℝ) (v : ℕ)
    (hMv : M * v ≤ Y) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    (hheight : (firstLabelModulus A e short aux r : ℝ) / M ≤ N ^ (-(99 / 10000 : ℝ))) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖actualFirstSchwartzPoisson A e N hN1 f ψ short aux r v‖ ≤
      (M : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) * N ^ (-9 : ℝ) := by
  classical
  intro hN1 ψ
  have hN0 := Threshold.pos_of_quarter_le hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hder := typeIJointSchwartz_order_l1_M0 hN M Y hM hY 1000
    (by norm_num [DICutoff.order]) j i hR X Z v
    (by rw [abs_of_nonneg (Nat.cast_nonneg v)]; exact_mod_cast hMv)
  have hpay := joint_low_height_derivative_payment hN hM0
    (Nat.cast_nonneg (firstLabelModulus A e short aux r))
    (integral_nonneg fun x => norm_nonneg (iteratedDeriv 1000 (ψ : ℝ → ℂ) x)) hder hheight
  unfold actualFirstSchwartzPoisson actualFirstLabelFunctional
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    let C := retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN1) f aux r h.2.1
    let c := fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1
    have hs (a : ℕ) :
        ‖∑' h : ℤ, if h = 0 then 0 else
          unitSingleSchwartzFrequency ψ (firstLabelModulus A e short aux r) (c a) {v} (fun _ => 1) h‖ ≤
          (M : ℝ) * N ^ (-9 : ℝ) := by
      change ‖∑' h : ℤ,
        firstSchwartzNonzero ψ (firstLabelModulus A e short aux r) (c a) {v} (fun _ => 1) h‖ ≤ _
      apply (norm_tsum_le_tsum_norm
        (firstSchwartzNonzero_summable_norm ψ (firstLabelModulus A e short aux r) (c a) {v} (fun _ => 1))).trans
      apply (firstSchwartzNonzero_tsum_norm ψ 1000 (by omega)
        (firstLabelModulus A e short aux r) (c a) {v} (fun _ => 1)).trans
      simpa only [sum_singleton, norm_one, mul_one] using hpay
    have hm := Dispersion.retainedRootWFWeight_l1_bound A preCutoff e hN f hf aux r
      h.1 h.2.1 h.2.2.1 hr hrN
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ a ∈ retainedAuxiliaryRoots A e aux, ‖C a‖ * ((M : ℝ) * N ^ (-9 : ℝ)) := by
        apply sum_le_sum
        intro a ha
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hs a) (norm_nonneg _)
      _ = (∑ a ∈ retainedAuxiliaryRoots A e aux, ‖C a‖) * ((M : ℝ) * N ^ (-9 : ℝ)) :=
        (sum_mul _ _ _).symm
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * ((M : ℝ) * N ^ (-9 : ℝ)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  · simp only [dite_eq_right h, norm_zero]
    positivity

end
end Erdos287.ClassicalDI.TypeI
