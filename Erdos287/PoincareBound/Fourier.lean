module

public import Erdos287.PoincareBound.Periodization
public import Erdos287.MaassPoincare.HeightPairing

/-! Exact finite horizontal Parseval for the actual Poincaré seed phases. -/

@[expose] public section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped ComplexConjugate
open scoped Classical

def fourierPolynomial (I : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ I, a n * phase n x

theorem fourierPolynomial_continuous (I : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (fourierPolynomial I a) :=
  continuous_finsetSum I (fun n _ => continuous_const.mul (phase_continuous n))

theorem integral_phase_pair (n m : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, phase n x * conj (phase m x)) = if n = m then 1 else 0 := by
  simp_rw [phase_conj, phase_mul]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_phase]
  by_cases hnm : n = m
  · simp [hnm]
  · have hne : n + -m ≠ 0 := by omega
    simp [hnm, hne]

theorem integral_fourierPolynomial_mul_conj (I : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in Ico (0 : ℝ) 1, fourierPolynomial I a x * conj (fourierPolynomial I a x)) =
      ∑ n ∈ I, a n * conj (a n) := by
  have hc (n m : ℤ) : Continuous (fun x : ℝ =>
      (a n * conj (a m)) * (phase n x * conj (phase m x))) :=
    continuous_const.mul ((phase_continuous n).mul (Complex.continuous_conj.comp (phase_continuous m)))
  have hi (n m : ℤ) : IntegrableOn (fun x : ℝ =>
      (a n * conj (a m)) * (phase n x * conj (phase m x))) (Ico (0 : ℝ) 1) :=
    ((hc n m).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have heq (x : ℝ) : fourierPolynomial I a x * conj (fourierPolynomial I a x) =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (a m)) * (phase n x * conj (phase m x)) := by
    simp only [fourierPolynomial, map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro m hm
    ring
  simp_rw [heq]
  rw [integral_finsetSum I (fun n _ => integrable_finsetSum I (fun m _ => hi n m))]
  apply sum_congr rfl
  intro n hn
  rw [integral_finsetSum I (fun m _ => hi n m)]
  simp_rw [integral_const_mul, integral_phase_pair]
  rw [sum_eq_single n]
  · simp
  · intro m hm hmn
    simp [Ne.symm hmn]
  · exact fun h => (h hn).elim

theorem integral_fourierPolynomial_norm_sq (I : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in Ico (0 : ℝ) 1, ‖fourierPolynomial I a x‖ ^ 2) = ∑ n ∈ I, ‖a n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ x in Ico (0 : ℝ) 1, fourierPolynomial I a x * conj (fourierPolynomial I a x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Complex.mul_conj', Complex.ofReal_pow]
    _ = ∑ n ∈ I, a n * conj (a n) := integral_fourierPolynomial_mul_conj I a
    _ = _ := by
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro n hn
      rw [Complex.mul_conj', Complex.ofReal_pow]

def seedCombination (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ n ∈ I, a n * seed n (φ n) z

theorem seedCombination_horocycle (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    seedCombination I a φ (UpperHalfPlane.ofComplex ⟨x, y⟩) =
      fourierPolynomial I (fun n => a n * φ n y) x := by
  unfold seedCombination fourierPolynomial
  apply sum_congr rfl
  intro n hn
  rw [seed_ofComplex_horocycle n (φ n) hy]
  exact (mul_assoc _ _ _).symm

theorem integral_seedCombination_horizontal_sq (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, ‖seedCombination I a φ (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2) =
      ∑ n ∈ I, ‖a n‖ ^ 2 * ‖φ n y‖ ^ 2 := by
  simp_rw [seedCombination_horocycle I a φ hy]
  rw [integral_fourierPolynomial_norm_sq]
  apply sum_congr rfl
  intro n hn
  rw [norm_mul, mul_pow]

end

end Erdos287.PoincareBound
