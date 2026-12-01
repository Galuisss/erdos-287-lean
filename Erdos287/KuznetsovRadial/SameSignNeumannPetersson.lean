import Erdos287.KuznetsovRadial.SameSignNeumannArithmetic
import Erdos287.HolomorphicPoincare.NormalizedSpectralTrace

/-! The full odd-J Neumann contribution equals an actual all-even-weight Petersson trace. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform MaassPoincare HolomorphicPoincare
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def neumannPeterssonWeight {Y : ℝ} (g : LogTest Y) (k : ℕ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) / (Real.pi : ℂ) * (-Complex.I) ^ (2 * (k + 1)) *
    holomorphicTransform g.physical (2 * k + 1)

lemma norm_neumannPeterssonWeight_le {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    ‖neumannPeterssonWeight g k‖ ≤
      (2 * derivativeBudget g / Real.pi) * (2 / 100 : ℝ) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ) := by
  have hD := derivativeBudget_nonneg g
  have hn : ((2 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 2 * k + 1)).le
  rw [neumannPeterssonWeight, norm_mul, norm_mul, norm_div, norm_pow,
    Complex.norm_natCast, norm_neg, Complex.norm_I, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (((2 * k + 1 : ℕ) : ℝ) / Real.pi) *
        (2 * derivativeBudget g * (1 / 100 : ℝ) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ)) := by
      gcongr
      exact holomorphicTransform_upper g _
    _ ≤ ((2 : ℝ) ^ (2 * k + 1) / Real.pi) *
        (2 * derivativeBudget g * (1 / 100 : ℝ) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ)) := by gcongr
    _ = _ := by simp only [div_pow, one_pow]; ring

theorem summable_norm_neumannPeterssonWeight {Y : ℝ} (g : LogTest Y) :
    Summable (fun k : ℕ => ‖neumannPeterssonWeight g k‖) := by
  have hs : Summable (fun n : ℕ => (2 * derivativeBudget g / Real.pi) * (2 / 100 : ℝ) ^ n /
      (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (2 / 100)).mul_left
      (2 * derivativeBudget g / Real.pi)
  have hh := hs.comp_injective (by
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_neumannPeterssonWeight_le g) hh

lemma neumannPeterssonWeight_mul_kernel {Y : ℝ} (g : LogTest Y) {N : ℕ}
    (n m k : ℕ) (q : Modulus N) :
    neumannPeterssonWeight g k *
      (kloostermanSum q.val n m * normalizedBesselKernel (2 * (k + 1)) n m q.val) =
      neumannArithmeticTerm g n m k q := by
  have hphase : (-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1)) = 1 := by
    rw [← pow_add, show 2 * (k + 1) + 2 * (k + 1) = 4 * (k + 1) by omega, pow_mul]
    norm_num
  have hn : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.property.1.ne'
  unfold neumannPeterssonWeight normalizedBesselKernel neumannArithmeticTerm neumannTerm
  rw [hn]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  calc
    _ = (2 * ((2 * k + 1 : ℕ) : ℂ)) * holomorphicTransform g.physical (2 * k + 1) *
        (kloostermanSum q.val n m / (q.val : ℂ)) *
        Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)
          (4 * (Real.pi : ℂ) * (Real.sqrt ((n : ℝ) * m) : ℂ) / (q.val : ℂ)) *
        ((-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1))) := by
      field_simp
      <;> ring
    _ = _ := by rw [hphase]; ring

def neumannHolomorphicSpectrum {Y : ℝ} (g : LogTest Y) (N n m : ℕ) [NeZero N] : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k *
    ∑' i : (nativeSpectralBasis N (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nativeSpectralBasis N (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient ((nativeSpectralBasis N (2 * (k + 1))).forms i) m))

def neumannDiagonal {Y : ℝ} (g : LogTest Y) : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k

/-- A genuine all-weight holomorphic trace of the Neumann part, including endpoint weight two. -/
theorem neumannHolomorphicSpectrum_eq {Y : ℝ} (g : LogTest Y) {N n m : ℕ} [NeZero N]
    (hn : 0 < n) (hm : 0 < m) :
    neumannHolomorphicSpectrum g N n m =
      (if n = m then neumannDiagonal g else 0) +
        ∑' q : Modulus N, kloostermanSum q.val n m / (q.val : ℂ) *
          neumannProjection g (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
  classical
  have hs := (summable_norm_neumannArithmeticTerm g (N := N) n m hm).of_norm
  have hdiag : Summable (fun k : ℕ => neumannPeterssonWeight g k *
      (if n = m then (1 : ℂ) else 0)) :=
    (summable_norm_neumannPeterssonWeight g).of_norm.mul_right _
  unfold neumannHolomorphicSpectrum
  have he (k : ℕ) := holomorphic_petersson_trace (N := N)
    (by omega : 1 ≤ k + 1) hn hm
  trans ∑' k : ℕ, (neumannPeterssonWeight g k * (if n = m then (1 : ℂ) else 0) +
    ∑' q : Modulus N, neumannArithmeticTerm g n m k q)
  · apply tsum_congr
    intro k
    rw [he k, mul_add]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr (fun q => neumannPeterssonWeight_mul_kernel g n m k q)
  rw [hdiag.tsum_add hs.prod, neumannArithmeticTerm_tsum_comm g n m hm]
  congr 1
  by_cases hnm : n = m <;> simp [hnm, neumannDiagonal]

end

end Erdos287.KuznetsovRadial
