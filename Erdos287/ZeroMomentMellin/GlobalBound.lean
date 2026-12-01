import Erdos287.ZeroMomentMellin.ZetaProduct
import Erdos287.ZeroMomentMellin.FourierTails

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

theorem rpow_series_le_two_add_inv {ε : ℝ} (hε : 0 < ε) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - ε)) ≤ 2 + ε⁻¹ := by
  have hs : 1 < (1 + (ε : ℂ)).re := by simpa using hε
  have heq : ((∑' n : ℕ, (n : ℝ) ^ (-1 - ε) : ℝ) : ℂ) = riemannZeta (1 + (ε : ℂ)) := by
    rw [Complex.ofReal_tsum, ← tsum_riemannZetaSummand hs]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    change ((n : ℝ) : ℂ) ^ ((-1 - ε : ℝ) : ℂ) = (n : ℂ) ^ (-(1 + (ε : ℂ)))
    congr 1
    push_cast
    ring
  have hbound := ZetaApprox.norm_zeta_sub_pole hs
  have hζ : ‖riemannZeta (1 + (ε : ℂ))‖ ≤ 2 + ε⁻¹ := by
    have hn : ‖(1 : ℂ) + ε‖ = 1 + ε := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have htri := (norm_add_le (riemannZeta (1 + (ε : ℂ)) - 1 / ε) (1 / (ε : ℂ)))
    simp only [sub_add_cancel] at htri
    have hi : ‖1 / (ε : ℂ)‖ = ε⁻¹ := by simp [Real.norm_of_nonneg hε.le, one_div]
    rw [show (1 + (ε : ℂ)) - 1 = ε by ring, hn] at hbound
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hbound
    have hratio : (1 + ε) / (1 + ε) = 1 := div_self (by linarith)
    rw [hratio] at hbound
    rw [hi] at htri
    linarith
  have hn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-1 - ε) := tsum_nonneg (fun _ ↦ by positivity)
  rw [← heq, Complex.norm_real, Real.norm_of_nonneg hn] at hζ
  exact hζ

theorem pairMajorant_tsum_bound {v : ℝ} (hv : 0 < v) :
    (∑' x : ℕ × ℕ, pairMajorant v⁻¹ x) ≤ (v + 2) ^ 3 := by
  let ε := v⁻¹
  have hε : 0 < ε := inv_pos.mpr hv
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 - ε)
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 - 2 * ε)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hg : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have hff : Summable (fun x : ℕ × ℕ ↦ f x.1 * f x.2) :=
    hf.mul_of_nonneg hf (fun _ ↦ by dsimp [f]; positivity) (fun _ ↦ by dsimp [f]; positivity)
  have htriple : Summable (fun x : ℕ × (ℕ × ℕ) ↦ g x.1 * (f x.2.1 * f x.2.2)) :=
    hg.mul_of_nonneg hff (fun _ ↦ by dsimp [g]; positivity) (fun _ ↦ by dsimp [f]; positivity)
  have hle := tsum_comp_le_tsum_of_inj htriple (fun _ ↦ by dsimp [f, g]; positivity) gcdCoordinates_injective
  have hgs : (∑' n, g n) ≤ v + 2 := by
    apply (rpow_series_le_two_add_inv (show 0 < 2 * ε by positivity)).trans
    dsimp [ε]
    rw [mul_inv_rev, inv_inv]
    nlinarith
  have hfs : (∑' n, f n) ≤ v + 2 := by simpa [f, ε, add_comm] using rpow_series_le_two_add_inv hε
  calc
    _ ≤ (∑' n, g n) * ((∑' n, f n) * ∑' n, f n) := by
      rw [hf.tsum_mul_tsum hf hff, hg.tsum_mul_tsum hff htriple]
      simpa only [Function.comp_def, gcdCoordinates, pairMajorant, f, g, ε, mul_assoc] using hle
    _ ≤ (v + 2) * ((v + 2) * (v + 2)) := by
      have hf0 : 0 ≤ ∑' n, f n := tsum_nonneg (fun _ ↦ by dsimp [f]; positivity)
      have hffb := mul_le_mul hfs hfs hf0 (by linarith : 0 ≤ v + 2)
      exact mul_le_mul hgs hffb (mul_nonneg hf0 hf0) (by linarith)
    _ = _ := by ring

theorem integral_count_eq_tsum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {f : α → ℝ} (hf : Integrable f Measure.count) : (∫ x, f x ∂Measure.count) = ∑' x, f x := by
  rw [integral_countable hf]
  simp

theorem tuplePairMajorant_tsum_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (∑' x : (Fin k → ℕ) × (Fin k → ℕ), tuplePairMajorant k ε x) =
      (∑' x : ℕ × ℕ, pairMajorant ε x) ^ k := by
  let e : ((Fin k → ℕ) × (Fin k → ℕ)) ≃ (Fin k → ℕ × ℕ) :=
    ⟨fun x i ↦ (x.1 i, x.2 i), fun x ↦ (fun i ↦ (x i).1, fun i ↦ (x i).2),
      (by intro x; rfl), (by intro x; funext i; rfl)⟩
  have hcount : Measure.pi (fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) = Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp
  have hi : Integrable (pairMajorant ε) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pairMajorant_nonneg ε _)] using pairMajorant_summable hε
  have hpi := Integrable.fintype_prod (μ := fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) (fun _ ↦ hi)
  rw [hcount] at hpi
  calc
    _ = ∑' x : Fin k → ℕ × ℕ, ∏ i, pairMajorant ε (x i) := e.tsum_eq _
    _ = ∫ x : Fin k → ℕ × ℕ, ∏ i, pairMajorant ε (x i) ∂Measure.count := (integral_count_eq_tsum hpi).symm
    _ = ∏ _i : Fin k, ∫ x, pairMajorant ε x ∂Measure.count := by
      rw [← hcount]
      exact integral_fintype_prod_eq_prod (fun _ ↦ pairMajorant ε)
    _ = _ := by rw [integral_count_eq_tsum hi]; simp

theorem primeDirichletFactor_eulerProduct_norm_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {N : ℝ} (hN : 1 < N) (hv : 1 ≤ Real.log N) (s s' : Fin k → ℝ) :
    ‖∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p s s'‖ ≤
      (1 + Real.log N) ^ (6 * k) := by
  have hW : (preSieveModulus U A.modulus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (preSieveModulus_pos U A.modulus).ne'
  have hWr : (preSieveModulus U A.modulus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (preSieveModulus_pos U A.modulus).ne'
  have heq : (∏' p : OutsidePrime (preSieveModulus U A.modulus), primeDirichletFactor k N p s s') =
      (preSieveModulus U A.modulus : ℂ) *
        ∑' x : (Fin k → ℕ) × (Fin k → ℕ), crtDirichletTerm A U N x s s' := by
    rw [crtDirichletTerm_tsum_eulerProduct A U hN, ← mul_assoc, mul_inv_cancel₀ hW, one_mul]
  rw [heq, norm_mul, Complex.norm_natCast]
  have hsum := crtDirichletTerm_norm_summable A U hN s s'
  calc
    _ ≤ (preSieveModulus U A.modulus : ℝ) * ∑' x, ‖crtDirichletTerm A U N x s s'‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) (Nat.cast_nonneg _)
    _ ≤ (preSieveModulus U A.modulus : ℝ) *
        ∑' x, (preSieveModulus U A.modulus : ℝ)⁻¹ * tuplePairMajorant k (Real.log N)⁻¹ x := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact hsum.tsum_le_tsum (fun x ↦ crtDirichletTerm_norm_le A U hN x s s')
        ((tuplePairMajorant_summable k (inv_pos.mpr (Real.log_pos hN))).mul_left _)
    _ = (∑' x : ℕ × ℕ, pairMajorant (Real.log N)⁻¹ x) ^ k := by
      rw [tsum_mul_left, ← mul_assoc, mul_inv_cancel₀ hWr, one_mul,
        tuplePairMajorant_tsum_eq k (inv_pos.mpr (Real.log_pos hN))]
    _ ≤ ((Real.log N + 2) ^ 3) ^ k :=
      pow_le_pow_left₀ (tsum_nonneg (pairMajorant_nonneg _)) (pairMajorant_tsum_bound (Real.log_pos hN)) _
    _ ≤ _ := by
      have hbase : Real.log N + 2 ≤ (1 + Real.log N) ^ 2 := by nlinarith
      calc
        _ ≤ (((1 + Real.log N) ^ 2) ^ 3) ^ k :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) hbase 3) k
        _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; omega

end

end Erdos287.ZeroMomentMellin
