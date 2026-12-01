import Erdos287.RootDistributionReduction.GammaDispersion.MeanFrequency
import Erdos287.RootDistributionReduction.PrefixZeroMode.PairWindow
import Erdos287.RootDistributionReduction.ModerateTypeI.HighJointDerivatives
import Erdos287.RootDistributionReduction.CutoffEulerBounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set
open scoped Classical SchwartzMap ContDiff

theorem normalized_product_derivative_bound (j : ℕ) {M A B : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g)
    (hfi : ∀ i ≤ j, ∀ x, M ^ i * |iteratedDeriv i f x| ≤ A ^ i)
    (hgi : ∀ i ≤ j, ∀ x, M ^ i * |iteratedDeriv i g x| ≤ B ^ i) (x : ℝ) :
    M ^ j * |iteratedDeriv j (f * g) x| ≤ (A + B) ^ j := by
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  calc
    _ ≤ M ^ j * ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (j - i) g x| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hM _)
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        (M ^ i * |iteratedDeriv i f x|) * (M ^ (j - i) * |iteratedDeriv (j - i) g x|) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [show M ^ j = M ^ i * M ^ (j - i) by rw [← pow_add, Nat.add_sub_of_le hij]]
      ring
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A ^ i * B ^ (j - i) := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfi i hij x) (Nat.cast_nonneg _))
        (hgi (j - i) (by omega) x) (by positivity) (by positivity)
    _ = _ := by
      rw [add_pow]
      apply sum_congr rfl
      intro i hi
      ring

theorem phi_scaled_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    M ^ j * |iteratedDeriv j (fun u : ℝ ↦ DICutoff.phi r (u / M)) x| ≤
      (16 * (r + 1 : ℝ)) ^ j := by
  have hc : ContDiff ℝ j (DICutoff.phi r) := (DICutoff.phi_contDiff r).of_le (by simp)
  have he : (fun u : ℝ ↦ DICutoff.phi r (u / M)) = fun u ↦ DICutoff.phi r (M⁻¹ * u) := by
    funext u; rw [div_eq_mul_inv, mul_comm u]
  rw [he, iteratedDeriv_comp_const_mul hc, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hM)]
  calc
    _ ≤ M ^ j * ((M⁻¹) ^ j * (16 * (r + 1 : ℝ)) ^ j) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (DICutoff.phi_derivative_bound r j hj _) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hM.ne', one_pow, one_mul]

def pairWindowDerivativeScale (rPhi r : ℕ) (M w : ℝ) (m n : ℕ) : ℝ :=
  16 * (rPhi + 1 : ℝ) + 8 * (r + 1 : ℝ) * M * m / w + 8 * (r + 1 : ℝ) * M * n / w

theorem pairProductCutoff_normalized_derivative (rPhi r j : ℕ) (hjPhi : j ≤ rPhi + 1)
    (hjr : j ≤ r + 1) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ) (m n : ℕ) (x : ℝ) :
    M ^ j * |iteratedDeriv j (pairProductCutoff rPhi r M w L R w L R m n) x| ≤
      (pairWindowDerivativeScale rPhi r M w m n) ^ j := by
  let f : ℝ → ℝ := fun u ↦ DICutoff.phi rPhi (u / M)
  let g : ℝ → ℝ := fun u ↦ typeILongCutoff r w L R (u * m)
  let z : ℝ → ℝ := fun u ↦ typeILongCutoff r w L R (u * n)
  have hf : ContDiff ℝ ∞ f := (DICutoff.phi_contDiff rPhi).comp (contDiff_id.div_const M)
  have hg : ContDiff ℝ ∞ g := (typeILongCutoff_contDiff r w L R).comp (contDiff_id.mul contDiff_const)
  have hz : ContDiff ℝ ∞ z := (typeILongCutoff_contDiff r w L R).comp (contDiff_id.mul contDiff_const)
  have hfi (i : ℕ) (hi : i ≤ j) (u : ℝ) := phi_scaled_derivative_bound rPhi i (hi.trans hjPhi) hM u
  have hgi (i : ℕ) (hi : i ≤ j) (u : ℝ) :
      M ^ i * |iteratedDeriv i g u| ≤ (8 * (r + 1 : ℝ) * M * m / w) ^ i := by
    simpa only [g, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))] using
      typeILongCutoff_product_derivative_bound r i (hi.trans hjr) hw hM.le L R u (m : ℝ)
  have hzi (i : ℕ) (hi : i ≤ j) (u : ℝ) :
      M ^ i * |iteratedDeriv i z u| ≤ (8 * (r + 1 : ℝ) * M * n / w) ^ i := by
    simpa only [z, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))] using
      typeILongCutoff_product_derivative_bound r i (hi.trans hjr) hw hM.le L R u (n : ℝ)
  have hfg (i : ℕ) (hi : i ≤ j) (u : ℝ) := normalized_product_derivative_bound i hM.le
    (by positivity : 0 ≤ 16 * (rPhi + 1 : ℝ)) (by positivity : 0 ≤ 8 * (r + 1 : ℝ) * M * m / w)
    f g (hf.of_le (by simp)) (hg.of_le (by simp))
    (fun a ha ↦ hfi a (ha.trans hi)) (fun a ha ↦ hgi a (ha.trans hi)) u
  exact normalized_product_derivative_bound j hM.le (by positivity) (by positivity) (f * g) z
    ((hf.mul hg).of_le (by simp)) (hz.of_le (by simp)) hfg hzi x

theorem pairProductSchwartz_normalized_derivative (rPhi r j : ℕ) (hjPhi : j ≤ rPhi + 1)
    (hjr : j ≤ r + 1) {M w : ℝ} (hM : 0 < M) (hw : 0 < w) (L R : ℝ) (m n : ℕ) (x : ℝ) :
    M ^ j * ‖iteratedDeriv j (pairProductSchwartz rPhi r hM w L R w L R m n : ℝ → ℂ) x‖ ≤
      (pairWindowDerivativeScale rPhi r M w m n) ^ j := by
  change M ^ j * ‖iteratedDeriv j (fun u : ℝ ↦
    (pairProductCutoff rPhi r M w L R w L R m n u : ℂ)) x‖ ≤ _
  rw [BFMCoefficients.iteratedDeriv_ofReal (pairProductCutoff_contDiff rPhi r M w L R w L R m n)]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    pairProductCutoff_normalized_derivative rPhi r j hjPhi hjr hM hw L R m n x

end

end Erdos287.PairPrimeMoment
