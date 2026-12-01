import Erdos287.RatioAverage.RoughNumerics

/-! Concrete boxes of at most eight interval-restricted rough factors. -/

namespace Erdos287.RatioAverage

open scoped Classical

structure RoughBox (k : ℕ) where
  frontKind : RoughFactors.Kind
  tailKind : Fin k → RoughFactors.Kind
  frontLower : ℕ
  frontUpper : ℕ
  tailLower : Fin k → ℕ
  tailUpper : Fin k → ℕ

noncomputable def roughFactor (kind : RoughFactors.Kind) (w : ℝ) (n : ℕ) : ℂ :=
  if RoughMoebius.isRough w 1 n then RoughFactors.factor kind n else 0

/-- The actual product convolution of one front factor and `k` complementary interval factors. -/
noncomputable def RoughBox.coefficient {k : ℕ} (B : RoughBox k) (w : ℝ) (A Z n : ℕ) : ℂ :=
  intervalConvolution (dyadicTailBox B.tailLower B.tailUpper) (fun x => ∏ i, x i)
    (fun x => ∏ i, roughFactor (B.tailKind i) w (x i))
    (roughFactor B.frontKind w) B.frontLower B.frontUpper A Z n

theorem norm_roughFactor_le {v : ℝ} (hv : 0 ≤ v) (kind : RoughFactors.Kind) (w : ℝ)
    (n : ℕ) (hlog : Real.log n ≤ v) : ‖roughFactor kind w n‖ ≤ 2 + v := by
  unfold roughFactor
  split_ifs
  · cases kind with
    | one => simp only [RoughFactors.factor, norm_one]; linarith
    | log =>
      rw [RoughFactors.factor, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
      linarith
    | moebius =>
      have hh : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        norm_cast
        exact ArithmeticFunction.abs_moebius_le_one
      exact hh.trans (by linarith)
  · rw [norm_zero]
    linarith

theorem four_mul_support_le_exp {v V : ℝ} (hv : 6 ≤ v)
    (hV : V ≤ Real.exp (v / 3)) : 4 * V ≤ Real.exp v := by
  have hfour : 4 ≤ Real.exp (2 * v / 3) := by
    have := Real.add_one_le_exp (2 * v / 3)
    linarith
  calc
    _ ≤ 4 * Real.exp (v / 3) := by gcongr
    _ ≤ Real.exp (v / 3) * Real.exp (2 * v / 3) := by nlinarith [Real.exp_pos (v / 3)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem RoughBox.tail_l1 {k : ℕ} (B : RoughBox k) (hk : k ≤ 7)
    {v V T w : ℝ} (hv : 1000000000000000000000000 ≤ v) (hV : 0 ≤ V)
    (hVupper : V ≤ Real.exp (v / 3)) (hT : 1 ≤ T) (t : Fin k → ℝ)
    (ht : ∀ i, 1 ≤ t i) (hmax : ∀ i, t i ≤ T)
    (hL : ∀ i, t i ≤ B.tailLower i) (hU : ∀ i, (B.tailUpper i : ℝ) ≤ 2 * t i)
    (hprod : T * ∏ i, t i ≤ 2 * V) :
    (∑ x ∈ dyadicTailBox B.tailLower B.tailUpper,
      ‖∏ i, roughFactor (B.tailKind i) w (x i)‖) ≤ 256 * V / T * (2 + v) ^ 7 := by
  have hTpos : 0 < T := by linarith
  have hprod1 : 1 ≤ ∏ i, t i := Finset.one_le_prod₀ (fun i _ => ht i)
  have hTV : T ≤ 2 * V := (le_mul_of_one_le_right (by linarith) hprod1).trans hprod
  have htwoT : 2 * T ≤ Real.exp v := (by linarith : 2 * T ≤ 4 * V).trans
    (four_mul_support_le_exp (by linarith) hVupper)
  apply dyadicTailBox_l1 hk B.tailLower B.tailUpper t
    (fun i => roughFactor (B.tailKind i) w) hTpos hV (by linarith) ht hL hU hprod
  intro i n hn
  have hnpos : (0 : ℝ) < n := by
    have hh := (ht i).trans ((hL i).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1))
    linarith
  have hnupper : (n : ℝ) ≤ Real.exp v :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans ((hU i).trans
      ((mul_le_mul_of_nonneg_left (hmax i) (by norm_num)).trans htwoT))
  have hlog := Real.log_le_log hnpos hnupper
  rw [Real.log_exp] at hlog
  exact norm_roughFactor_le (by linarith) (B.tailKind i) w n hlog

end Erdos287.RatioAverage
