import Erdos287.BesselSeries.Native

/-! Native Bessel series on the full denominator half-plane `Re z > -1`. -/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselSeries
open scoped Topology

lemma factor_ne_zero {z : ℂ} (hz : -1 < z.re) (n : ℕ) :
    (n : ℂ) + 1 + z ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma hasDerivAt_term {z : ℂ} (hz : -1 < z.re) (w : ℂ) (n : ℕ) :
    HasDerivAt (fun z ↦ term w z n) (termDeriv w z n) z := by
  induction n with
  | zero => simpa [termDeriv] using (hasDerivAt_const z (1 : ℂ))
  | succ n ih =>
    have hfac : HasDerivAt (fun z : ℂ ↦ (n : ℂ) + 1 + z) 1 z :=
      (hasDerivAt_id z).const_add _
    have hdiv := (hasDerivAt_const z (w / (n + 1))).div hfac (factor_ne_zero hz n)
    have hmul := ih.mul hdiv
    simp only [term_succ] at hmul ⊢
    convert hmul using 1
    dsimp [termDeriv]
    rw [term_succ, orderSum_succ]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp [factor_ne_zero hz n, hn]
    ring

lemma gamma_orderProduct {z : ℂ} (hz : -1 < z.re) (n : ℕ) :
    Complex.Gamma (z + 1 + n) = Complex.Gamma (z + 1) * orderProduct z n := by
  have hgamma : Complex.Gamma (z + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (z + 1) (fun k he ↦ by
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  rw [← orderProduct_eq_pochhammer] at h
  exact (div_eq_iff hgamma).mp h |>.trans (mul_comm _ _)

lemma regularized_term_eq {z : ℂ} (hz : -1 < z.re) (w : ℂ) (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {z + 1} n * w ^ n =
      term w z n / Complex.Gamma (z + 1) := by
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton]
  rw [gamma_orderProduct hz]
  simp only [term, div_eq_mul_inv, mul_inv_rev]
  ring

lemma regularized_eq_tsum {z : ℂ} (hz : -1 < z.re) (w : ℂ) :
    Complex.regularizedHGFun 0 {z + 1} w =
      (∑' n : ℕ, term w z n) / Complex.Gamma (z + 1) := by
  change (∑' n : ℕ, Complex.regularizedHGFunSeries 0 {z + 1} n (fun _ ↦ w)) = _
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  simp_rw [regularized_term_eq hz]
  exact tsum_div_const

lemma summable_term_all {z : ℂ} (hz : -1 < z.re) (w : ℂ) : Summable (term w z) := by
  have hs : Summable (fun n : ℕ ↦
      Complex.regularizedHGFunSeries 0 {z + 1} n (fun _ ↦ w)) :=
    (Complex.regularizedHGFunSeries 0 {z + 1}).summable
      (by simp [Complex.radius_regularizedHGFunSeries_zero_eq_top])
  have hgamma : Complex.Gamma (z + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)
  apply (hs.mul_right (Complex.Gamma (z + 1))).congr
  intro n
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, regularized_term_eq hz]
  exact div_mul_cancel₀ _ hgamma

lemma besselJ_eq_prefactor_mul_remainder {z x : ℂ} (hz : -1 < z.re) :
    Complex.besselJ z x =
      (x / 2) ^ z / Complex.Gamma (z + 1) * (1 + remainder (-(x / 2) ^ 2) z) := by
  have ht : (∑' n : ℕ, term (-(x / 2) ^ 2) z n) =
      1 + remainder (-(x / 2) ^ 2) z := by
    rw [← (summable_term_all hz _).sum_add_tsum_nat_add 1]
    simp [remainder]
  rw [Complex.besselJ, regularized_eq_tsum hz, ht]
  ring

lemma norm_inv_factor_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -1 + δ ≤ z.re) (n : ℕ) :
    ‖((n : ℂ) + 1 + z)⁻¹‖ ≤ δ⁻¹ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + z)
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlo : δ ≤ ‖(n : ℂ) + 1 + z‖ := by linarith
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hδ hlo

lemma norm_term_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -1 + δ ≤ z.re)
    (w : ℂ) (n : ℕ) : ‖term w z n‖ ≤ (‖w‖ / δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ ‖(n : ℂ) + 1‖ := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hdiv : ‖w / (n + 1) / ((n : ℂ) + 1 + z)‖ ≤ ‖w‖ / δ := by
      rw [div_eq_mul_inv _ ((n : ℂ) + 1 + z), norm_mul]
      exact (mul_le_mul (by rw [norm_div]; exact div_le_self (norm_nonneg _) hn)
        (norm_inv_factor_le hδ hz n) (by positivity) (by positivity)).trans_eq (div_eq_mul_inv _ _).symm
    rw [term_succ, norm_mul]
    exact (mul_le_mul ih hdiv (by positivity) (by positivity)).trans_eq (pow_succ _ _).symm

lemma norm_orderSum_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -1 + δ ≤ z.re) (n : ℕ) :
    ‖orderSum z n‖ ≤ n / δ := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖((k : ℂ) + 1 + z)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, δ⁻¹ := Finset.sum_le_sum fun k _ ↦ norm_inv_factor_le hδ hz k
    _ = _ := by simp [div_eq_mul_inv]

lemma norm_termDeriv_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : -1 + δ ≤ z.re)
    (w : ℂ) (n : ℕ) : ‖termDeriv w z n‖ ≤ δ⁻¹ * (2 * ‖w‖ / δ) ^ n := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ = ‖term w z n‖ * ‖orderSum z n‖ := by simp [termDeriv]
    _ ≤ (‖w‖ / δ) ^ n * (n / δ) :=
      mul_le_mul (norm_term_le hδ hz w n) (norm_orderSum_le hδ hz n) (by positivity) (by positivity)
    _ ≤ (‖w‖ / δ) ^ n * (2 ^ n / δ) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv, mul_pow]; ring

lemma norm_remainder_le {δ : ℝ} (hδ : 0 < δ) {z w : ℂ} (hz : -1 + δ ≤ z.re)
    (hw : ‖w‖ / δ < 1) :
    ‖remainder w z‖ ≤ (‖w‖ / δ) / (1 - ‖w‖ / δ) := by
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖w‖ / δ) hw
  have hs := ((summable_term_all (by linarith : -1 < z.re) w).norm).comp_injective
    (fun _ _ h ↦ Nat.succ.inj h)
  calc
    _ ≤ ∑' n : ℕ, ‖term w z (n + 1)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, (‖w‖ / δ) ^ (n + 1) :=
      hs.tsum_le_tsum (fun n ↦ norm_term_le hδ hz w (n + 1))
        (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h))
    _ = _ := by
      simp_rw [pow_succ, mul_comm _ (‖w‖ / δ)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hw]
      ring

lemma hasDerivAt_remainder {δ : ℝ} (hδ : 0 < δ) {w z : ℂ} (hw : 2 * ‖w‖ / δ < 1)
    (hz : -1 + δ < z.re) :
    HasDerivAt (remainder w) (remainderDeriv w z) z := by
  let D : Set ℂ := {z | -1 + δ < z.re}
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * ‖w‖ / δ) hw
  have hu : Summable (fun n : ℕ ↦ δ⁻¹ * (2 * ‖w‖ / δ) ^ (n + 1)) :=
    (hgeom.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).mul_left _
  exact hasDerivAt_tsum_of_isPreconnected hu
    (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_gt Complex.reLm.isLinear (-1 + δ)).isPreconnected
    (fun n y hy ↦ hasDerivAt_term (by change -1 + δ < y.re at hy; linarith) w (n + 1))
    (fun n y hy ↦ norm_termDeriv_le hδ (le_of_lt hy) w (n + 1))
    hz ((summable_term_all (by linarith : -1 < z.re) w).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)) hz

end
end Erdos287.ClassicalDI.Bessel
