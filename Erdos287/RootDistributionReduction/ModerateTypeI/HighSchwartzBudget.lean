import Erdos287.RootDistributionReduction.ModerateTypeI.HighWidthBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.JointSchwartz
import Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail
import Mathlib.Analysis.Complex.RealDeriv

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set MeasureTheory
open scoped ContDiff SchwartzMap

private theorem iteratedDeriv_ofReal_high {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t ↦ (f t : ℂ)) = fun t ↦ ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt.ofReal_comp).deriv

theorem typeIJointSchwartz_tsupport (r : ℕ) {wM : ℝ} (hwM : 0 < wM) (wX : ℝ)
    (j i L R : ℕ) (hL : 0 < L) (X Y v : ℝ) :
    tsupport (typeIJointSchwartz r hwM wX j i L R hL X Y v : ℝ → ℂ) ⊆ Icc (L : ℝ) (R : ℝ) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hz (hn : u ≤ L ∨ (R : ℝ) ≤ u) : typeIJointSchwartz r hwM wX j i L R hL X Y v u = 0 := by
    change typeIHBLongSchwartz r hwM j i L R hL u * (typeILongCutoff r wX X Y (u * v) : ℂ) = 0
    rw [typeIHBLongSchwartz_zero r hwM j i L R hL hn, zero_mul]
  constructor
  · by_contra hn
    exact hu (hz (Or.inl (le_of_not_ge hn)))
  · by_contra hn
    exact hu (hz (Or.inr (le_of_not_ge hn)))

theorem typeIJointSchwartz_derivative_zero_outside (r a : ℕ) {wM : ℝ} (hwM : 0 < wM) (wX : ℝ)
    (j i L R : ℕ) (hL : 0 < L) (X Y v u : ℝ) (hu : u ∉ Icc (L : ℝ) (R : ℝ)) :
    iteratedDeriv a (typeIJointSchwartz r hwM wX j i L R hL X Y v : ℝ → ℂ) u = 0 := by
  have ht : u ∉ tsupport (typeIJointSchwartz r hwM wX j i L R hL X Y v : ℝ → ℂ) :=
    fun h ↦ hu (typeIJointSchwartz_tsupport r hwM wX j i L R hL X Y v h)
  have hz : iteratedFDeriv ℝ a (typeIJointSchwartz r hwM wX j i L R hL X Y v : ℝ → ℂ) u = 0 :=
    Function.notMem_support.mp (fun h ↦ ht (support_iteratedFDeriv_subset a h))
  rw [iteratedDeriv_eq_iteratedFDeriv, hz]
  rfl

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIJointSchwartz_high_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (a : ℕ) (ha : a ≤ DICutoff.order) (j i L R : ℕ) (hL : M - 1 ≤ L) (hR : (R : ℝ) ≤ N ^ (3 : ℕ))
    (X Z v u : ℝ) (hMv : (M : ℝ) * |v| ≤ Y) :
    (M : ℝ) ^ a * ‖iteratedDeriv a (typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i L R (by omega) X Z v : ℝ → ℂ) u‖ ≤
      N ^ ((a : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hM0 : 0 < M := by omega
  have hwM := typeILongWidth_pos hN0 hM0
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  by_cases hu : u ∈ Icc (L : ℝ) (R : ℝ)
  · have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hLc : (M : ℝ) - 1 ≤ L := by
      have hc : ((M - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
      simpa only [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] using hc
    have hu1 : 1 ≤ u := by linarith only [hM2, hLc, hu.1]
    have hMu : (M : ℝ) ≤ 2 * u := by linarith only [hM2, hLc, hu.1]
    by_cases hlast : i = j + (j - 1)
    · have he : (typeIJointSchwartz DICutoff.order hwM (typeILongWidth N Y) j i L R (by omega) X Z v : ℝ → ℂ) =
          fun x ↦ (typeILogJointCutoff DICutoff.order (typeILongWidth N M) (typeILongWidth N Y) L R X Z x v : ℂ) := by
        funext x
        rw [typeIJointSchwartz_apply, ite_eq_left hlast, typeILogJointCutoff, typeILogLongCutoff, typeIJointCutoff]
        simp only [Complex.ofReal_mul]
        ring
      have hc : ContDiff ℝ ∞ (fun x ↦ typeILogJointCutoff DICutoff.order (typeILongWidth N M) (typeILongWidth N Y) L R X Z x v) := by
        exact (typeILogLongCutoff_contDiff _ hwM hLp).mul
          ((typeILongCutoff_contDiff _ _ _ _).comp (contDiff_id.mul contDiff_const))
      rw [he, iteratedDeriv_ofReal_high hc]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact typeILogJointCutoff_high_point_derivative_M26 hN M Y hM0 hY a ha L R X Z u v hu1 (hu.2.trans hR) hMu hMv
    · have he : (typeIJointSchwartz DICutoff.order hwM (typeILongWidth N Y) j i L R (by omega) X Z v : ℝ → ℂ) =
          fun x ↦ (typeIJointCutoff DICutoff.order (typeILongWidth N M) (typeILongWidth N Y) L R X Z x v : ℂ) := by
        funext x
        rw [typeIJointSchwartz_apply, ite_eq_right hlast, one_mul]
      have hc : ContDiff ℝ ∞ (fun x ↦ typeIJointCutoff DICutoff.order (typeILongWidth N M) (typeILongWidth N Y) L R X Z x v) := by
        exact (typeILongCutoff_contDiff _ _ _ _).mul
          ((typeILongCutoff_contDiff _ _ _ _).comp (contDiff_id.mul contDiff_const))
      rw [he, iteratedDeriv_ofReal_high hc]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      apply (typeIJointCutoff_high_point_derivative_M26 hN M Y hM0 hY a ha L R X Z u v hMv).trans
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by linarith)
  · rw [typeIJointSchwartz_derivative_zero_outside _ _ hwM _ _ _ _ _ (by omega) _ _ _ _ hu, norm_zero, mul_zero]
    positivity

theorem typeIJointSchwartz_high_l1_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (X Z v : ℝ) (hMv : (M : ℝ) * |v| ≤ Y) :
    (M : ℝ) ^ DICutoff.order *
      (∫ u : ℝ, ‖iteratedDeriv DICutoff.order (typeIJointSchwartz DICutoff.order
        (typeILongWidth_pos (pos_of_M26_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
        j i (M - 1) (2 * M - 1) (by omega) X Z v : ℝ → ℂ) u‖) ≤
      M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hwM := typeILongWidth_pos hN0 (show 0 < M by omega)
  let ψ := typeIJointSchwartz DICutoff.order hwM (typeILongWidth N Y) j i (M - 1) (2 * M - 1) (by omega) X Z v
  have hint := (schwartz_iteratedDeriv_integrable ψ DICutoff.order).norm.const_mul ((M : ℝ) ^ DICutoff.order)
  have hz : ∀ u : ℝ, u ∉ Icc ((M - 1 : ℕ) : ℝ) ((2 * M - 1 : ℕ) : ℝ) →
      (M : ℝ) ^ DICutoff.order * ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) u‖ = 0 := by
    intro u hu
    rw [typeIJointSchwartz_derivative_zero_outside _ _ hwM _ _ _ _ _ (by omega) _ _ _ _ hu, norm_zero, mul_zero]
  have hlen : ((2 * M - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ) = M := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [← integral_const_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫ _u in Icc ((M - 1 : ℕ) : ℝ) ((2 * M - 1 : ℕ) : ℝ),
        N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
      apply setIntegral_mono_on hint.integrableOn (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro u hu
      exact typeIJointSchwartz_high_derivative_M26 hN M Y hM hY DICutoff.order le_rfl j i (M - 1) (2 * M - 1)
        le_rfl hR X Z v u hMv
    _ = _ := by simp [Real.volume_Icc, hlen]

end

end Erdos287.PairPrimeMoment
