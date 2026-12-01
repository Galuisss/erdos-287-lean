import Erdos287.FactorableUpper.DyadicCover
import Erdos287.FactorableUpper.FiniteProducts
import Erdos287.FactorableUpper.Separation

/-! A complete finite Fourier expansion of each actual dyadic prime box. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset
open scoped Classical

variable {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] {j : ℕ}

def tupleBoxIndicator (b : Fin j → ℕ) (p : Fin j → ℕ) : ℂ :=
  if ∀ i, dyadicIndex (p i) = b i then 1 else 0

def separatedBoxFactors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : Fin j → ℕ) (c : ι → Fin j → ZMod q) (m : ι → ZMod q) (J : ℕ) : List BoxFactor :=
  List.ofFn (fun i => dyadicPrimeFactor P hP (b i)
    (fun n => separatedPhase c m i (logCode J n)) (fun n => (norm_separatedPhase c m i _).le))

theorem separatedBoxFactors_length (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : Fin j → ℕ) (c : ι → Fin j → ZMod q) (m : ι → ZMod q) (J : ℕ) :
    (separatedBoxFactors P hP b c m J).length = j := by simp [separatedBoxFactors]

theorem prod_dyadicPrimeFactor (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : Fin j → ℕ) (phase : Fin j → ℕ → ℂ) (hphase : ∀ i n, ‖phase i n‖ ≤ 1)
    (p : Fin j → P) :
    (∏ i, (dyadicPrimeFactor P hP (b i) (phase i) (hphase i)).coeff (p i)) =
      tupleBoxIndicator b (fun i => p i) * ∏ i, phase i (p i) := by
  by_cases hb : ∀ i, dyadicIndex (p i) = b i
  · simp only [tupleBoxIndicator, if_pos hb, one_mul, dyadicPrimeFactor_apply]
    apply prod_congr rfl
    intro i hi
    rw [if_pos ⟨(p i).property, hb i⟩]
  · rw [tupleBoxIndicator, if_neg hb, zero_mul]
    obtain ⟨i, hi⟩ := not_forall.mp hb
    apply prod_eq_zero (mem_univ i)
    rw [dyadicPrimeFactor_apply, if_neg (by tauto)]

theorem separatedBoxWeight_apply (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : Fin j → ℕ) (c : ι → Fin j → ZMod q) (m : ι → ZMod q) (J n : ℕ) :
    boxWeight (separatedBoxFactors P hP b c m J) n =
      ∑ p : Fin j → P, tupleBoxIndicator b (fun i => p i) *
        (∏ i, separatedPhase c m i (logCode J (p i))) * pointMass (∏ i, (p i : ℕ)) n := by
  let f (i : Fin j) := (dyadicPrimeFactor P hP (b i)
    (fun n => separatedPhase c m i (logCode J n)) (fun n => (norm_separatedPhase c m i _).le)).coeff
  have hs (i : Fin j) (d : ℕ) (hd : f i d ≠ 0) : d ∈ P := by
    change (if d ∈ P ∧ dyadicIndex d = b i then _ else 0) ≠ 0 at hd
    split_ifs at hd with h
    · exact h.1
    · contradiction
  have heq : boxWeight (separatedBoxFactors P hP b c m J) = ∏ i, f i := by
    simp only [boxWeight, separatedBoxFactors, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [heq, prod_finite_support_expansion P f hs, arithmetic_sum_apply]
  simp only [ArithmeticFunction.smul_map, smul_eq_mul]
  refine Finset.sum_congr (by ext p; simp) ?_
  intro p hp
  rw [show (∏ i, f i (p i)) = tupleBoxIndicator b (fun i => p i) *
      ∏ i, separatedPhase c m i (logCode J (p i)) from
    prod_dyadicPrimeFactor P hP b _ _ p]

theorem dyadic_box_fourier_expansion (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : Fin j → ℕ) (A : ι → ℤ) (L : ι → ℕ) (c : ι → Fin j → ZMod q) (J n : ℕ) :
    (∑ p : Fin j → P, tupleBoxIndicator b (fun i => p i) *
      (∏ h, intervalCount q (A h) (L h) (∑ i, c h i * (logCode J (p i) : ZMod q))) *
        pointMass (∏ i, (p i : ℕ)) n) =
      ∑ m : ι → ZMod q, jointCoefficient A L m *
        boxWeight (separatedBoxFactors P hP b c m J) n := by
  simp_rw [interval_constraints_separated, mul_sum, sum_mul, separatedBoxWeight_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  ring

end

end Erdos287.FactorableUpper
