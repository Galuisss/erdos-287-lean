module

public import Erdos287.PoincareBound.Hilbert
public import Erdos287.PoincareBound.Vertical

/-! The uniform Hilbert bound for the actual scaled Fourier-height probes. -/

@[expose] public section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped Classical

def scaledProfile (g : ℝ → ℂ) (n : ℤ) : ℝ → ℂ := sqrtProfile g (n.natAbs : ℝ)

theorem scaledProfile_heightSupport (I : Finset ℤ) {g : ℝ → ℂ} {l u P : ℝ}
    (hl : 0 < l) (hP : 0 < P) (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ∀ n ∈ I, ∀ y, scaledProfile g n y ≠ 0 → l / (2 * P) ≤ y ∧ y ≤ u := by
  intro n hn y hy
  have ha : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr (hn0 n hn)
  exact sqrtProfile_uniform_heightSupport hl hP ha (hnP n hn) hcut hy

theorem scaledProfile_mass_sum (I : Finset ℤ) (a : ℤ → ℂ) {g : ℝ → ℂ} (hg : Continuous g)
    {l u : ℝ} (hl : 0 < l) (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖scaledProfile g n y‖ ^ 2)) =
      logMass g * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have ha (n : ℤ) (hn : n ∈ I) : (0 : ℝ) < n.natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (hn0 n hn)
  have hint (n : ℤ) (hn : n ∈ I) :
      IntegrableOn (fun y => ‖a n‖ ^ 2 * ((1 / y ^ 2) * ‖scaledProfile g n y‖ ^ 2)) (Ioi (0 : ℝ)) :=
    (integrableOn_sqrtProfile_mass hg hl (ha n hn) hcut).const_mul _
  have heq (y : ℝ) : (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖scaledProfile g n y‖ ^ 2) =
      ∑ n ∈ I, ‖a n‖ ^ 2 * ((1 / y ^ 2) * ‖scaledProfile g n y‖ ^ 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [heq]
  rw [integral_finsetSum I hint]
  calc
    _ = ∑ n ∈ I, ‖a n‖ ^ 2 * logMass g := by
      apply sum_congr rfl
      intro n hn
      rw [integral_const_mul]
      simp only [scaledProfile]
      rw [sqrtProfile_mass g (ha n hn)]
    _ = _ := by rw [← sum_mul, mul_comm]

def scaledCombinationL2 {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (g : ℝ → ℂ) (hg : Continuous g) {l u P : ℝ} (hl : 0 < l) (hP : 0 < P)
    (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) : Lp ℂ 2 (quotientArea N) :=
  combinationL2 hN I a (scaledProfile g) (fun n _ => sqrtProfile_continuous hg _)
    (div_pos hl (mul_pos (by norm_num) hP)) (scaledProfile_heightSupport I hl hP hcut hn0 hnP)

theorem scaledCombinationL2_norm_sq_le {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (g : ℝ → ℂ) (hg : Continuous g) {l u P : ℝ} (hl : 0 < l) (hP : 0 < P)
    (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP‖ ^ 2 ≤
      (1 + 2 * Real.pi * P / ((N : ℝ) * l)) * logMass g * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have h := combinationL2_synthesis_bound hN I a (scaledProfile g)
    (fun n _ => sqrtProfile_continuous hg _) (div_pos hl (mul_pos (by norm_num) hP))
    (scaledProfile_heightSupport I hl hP hcut hn0 hnP)
  rw [scaledProfile_mass_sum I a hg hl hcut hn0] at h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : 1 + Real.pi / ((N : ℝ) * (l / (2 * P))) =
      1 + 2 * Real.pi * P / ((N : ℝ) * l) := by field_simp
  simpa only [scaledCombinationL2, heq, mul_assoc] using h

end

end Erdos287.PoincareBound
