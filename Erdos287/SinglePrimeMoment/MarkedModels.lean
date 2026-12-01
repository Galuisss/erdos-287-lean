import Erdos287.SinglePrimeMoment.MarkedCappedEuler
import Erdos287.SinglePrimeMoment.SmallPrimeFreeze

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients ZeroMomentMellin EulerFactors

def primeCoordinateModel (N : ℝ) (p : ℕ) (s t : ℝ) : ℂ :=
  coordinateModel (1 / (p : ℝ)) (primePower p (mellinShift N s)) (primePower p (mellinShift N t))
    (primePower p (mellinShift N s + mellinShift N t))

def markedPrimeModel {k : ℕ} (N : ℝ) (i : Fin k) (p : ℕ) (s t : Fin k → ℝ) : ℂ :=
  ∏ r : Fin k, if r = i then 1 else primeCoordinateModel N p (s r) (t r)

def twoMarkedPrimeModel {k : ℕ} (N : ℝ) (i j : Fin k) (p : ℕ) (s t : Fin k → ℝ) : ℂ :=
  ∏ r : Fin k, if r = i ∨ r = j then 1 else primeCoordinateModel N p (s r) (t r)

theorem markedPrimeModel_eq {k n : ℕ} (e : (Fin 1 ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (p : ℕ) (s t : Fin k → ℝ) :
    markedPrimeModel N (e (.inl 0)) p s t = primeModel p
      (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r)))) := by
  classical
  unfold markedPrimeModel
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [Fin.prod_univ_one, ite_true, one_mul]
  apply Finset.prod_congr rfl
  intro r _
  have hneq : e (.inr r) ≠ e (.inl 0) := by
    intro h
    have hc := e.injective h
    cases hc
  rw [if_neg hneq]
  rfl

theorem twoMarkedPrimeModel_eq {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (N : ℝ) (p : ℕ) (s t : Fin k → ℝ) :
    twoMarkedPrimeModel N (e (.inl 0)) (e (.inl 1)) p s t = primeModel p
      (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r)))) := by
  classical
  unfold twoMarkedPrimeModel
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [Fin.prod_univ_two, true_or, or_true, ite_true, mul_one, one_mul]
  apply Finset.prod_congr rfl
  intro r _
  have hneq : ¬(e (.inr r) = e (.inl 0) ∨ e (.inr r) = e (.inl 1)) := by
    rintro (h | h) <;> have hc := e.injective h <;> cases hc
  rw [if_neg hneq]
  rfl

theorem markedPrimeModel_restore {k : ℕ} (N : ℝ) (i j : Fin k) (hij : i ≠ j)
    (p : ℕ) (s t : Fin k → ℝ) :
    markedPrimeModel N i p s t = twoMarkedPrimeModel N i j p s t * primeCoordinateModel N p (s j) (t j) := by
  classical
  have hpoint (r : Fin k) : (if r = i then 1 else primeCoordinateModel N p (s r) (t r)) =
      (if r = i ∨ r = j then 1 else primeCoordinateModel N p (s r) (t r)) *
      (if r = j then primeCoordinateModel N p (s r) (t r) else 1) := by
    by_cases hi : r = i
    · subst r; simp [hij]
    · by_cases hj : r = j
      · subst r; simp [hij, hij.symm]
      · simp [hi, hj]
  unfold markedPrimeModel twoMarkedPrimeModel
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib]
  simp

theorem primeCoordinateModel_ne_zero {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : 1 < N) (s t : ℝ) :
    primeCoordinateModel N p s t ≠ 0 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hz := (BFMCoefficients.mellinShift_re_pos hN s).le
  have ht := (BFMCoefficients.mellinShift_re_pos hN t).le
  have h := primeModel_ne_zero hp2 (fun _ : Fin 1 ↦ mellinShift N s) (fun _ ↦ mellinShift N t)
    (fun _ ↦ hz) (fun _ ↦ ht)
  simpa only [primeModel, Fin.prod_univ_one, primeCoordinateModel] using h

theorem markedPrimeModel_ne_zero {k : ℕ} {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : 1 < N)
    (i : Fin k) (s t : Fin k → ℝ) : markedPrimeModel N i p s t ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  split_ifs
  · exact one_ne_zero
  · exact primeCoordinateModel_ne_zero hp hN _ _

theorem twoMarkedPrimeModel_ne_zero {k : ℕ} {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : 1 < N)
    (i j : Fin k) (s t : Fin k → ℝ) : twoMarkedPrimeModel N i j p s t ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  split_ifs
  · exact one_ne_zero
  · exact primeCoordinateModel_ne_zero hp hN _ _

end

end Erdos287.SinglePrimeMoment
