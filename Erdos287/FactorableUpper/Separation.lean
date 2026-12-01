import Erdos287.FactorableUpper.IntervalFourier

/-! Simultaneous interval constraints as a finite sum of separated unit-modulus phases. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset
open scoped Classical

variable {q : ℕ} [NeZero q]

lemma stdAddChar_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, ZMod.stdAddChar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp only [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def jointCoefficient (A : ι → ℤ) (L : ι → ℕ) (m : ι → ZMod q) : ℂ :=
  ∏ i, intervalCoefficient q (A i) (L i) (m i)

def separatedPhase (c : ι → κ → ZMod q) (m : ι → ZMod q) (j : κ) (x : ZMod q) : ℂ :=
  ZMod.stdAddChar ((∑ i, m i * c i j) * x)

theorem linear_phase_separation (c : ι → κ → ZMod q) (m : ι → ZMod q) (x : κ → ZMod q) :
    (∏ i, ZMod.stdAddChar (m i * ∑ j, c i j * x j)) =
      ∏ j, separatedPhase c m j (x j) := by
  classical
  simp only [separatedPhase, ← stdAddChar_sum]
  congr 1
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  ring

theorem interval_constraints_separated (A : ι → ℤ) (L : ι → ℕ)
    (c : ι → κ → ZMod q) (x : κ → ZMod q) :
    (∏ i, intervalCount q (A i) (L i) (∑ j, c i j * x j)) =
      ∑ m : ι → ZMod q, jointCoefficient A L m * ∏ j, separatedPhase c m j (x j) := by
  classical
  simp_rw [intervalCount_fourier]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro m hm
  rw [prod_mul_distrib, linear_phase_separation]
  rfl

theorem jointCoefficient_l1 (A : ι → ℤ) (L : ι → ℕ) (hL : ∀ i, L i ≤ q) :
    (∑ m : ι → ZMod q, ‖jointCoefficient A L m‖) ≤
      (3 + 2 * Real.log q) ^ Fintype.card ι := by
  classical
  simp only [jointCoefficient, norm_prod]
  have hsum : (∏ i : ι, ∑ m : ZMod q, ‖intervalCoefficient q (A i) (L i) m‖) =
      ∑ m : ι → ZMod q, ∏ i, ‖intervalCoefficient q (A i) (L i) (m i)‖ :=
    Fintype.prod_sum (fun i (m : ZMod q) => ‖intervalCoefficient q (A i) (L i) m‖)
  rw [← hsum]
  calc
    _ ≤ ∏ _i : ι, (3 + 2 * Real.log q) := by
      apply prod_le_prod₀
      · intro i hi
        exact sum_nonneg (fun _ _ => norm_nonneg _)
      · intro i hi
        exact intervalCoefficient_l1 (A i) (hL i)
    _ = _ := by simp

theorem norm_separatedPhase (c : ι → κ → ZMod q) (m : ι → ZMod q) (j : κ) (x : ZMod q) :
    ‖separatedPhase c m j x‖ = 1 := Kloosterman.stdAddChar_norm _

end

end Erdos287.FactorableUpper
