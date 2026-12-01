import Erdos287.ClassicalDI.SharedShort.UnitZero.All

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The original first-Cauchy masses cancel the retained `V/S` normalization exactly. -/
theorem root_family_first_cauchy_normalization {S M V x G A E eps : ℝ}
    (hS : 0 < S) (_hM : 0 ≤ M) (hV : 0 ≤ V) (hx : 0 ≤ x)
    (_hG : 0 ≤ G) (hA : 0 ≤ A) (hE : 0 ≤ E) (heps : 0 ≤ eps)
    (hGb : G ≤ 2 * S * E) (hAb : A ≤ 2 * M * E) (hMV : M * V ≤ x) :
    G * A * (x * V / S * eps) ≤ 4 * x ^ 2 * E ^ 2 * eps := by
  calc
    _ ≤ (2 * S * E) * (2 * M * E) * (x * V / S * eps) := by gcongr
    _ = 4 * (M * V) * x * E ^ 2 * eps := by field_simp; ring
    _ ≤ 4 * x * x * E ^ 2 * eps := by gcongr
    _ = _ := by ring

/-- Actual WF and HB square norms pay the original first Cauchy with common-scale cost. -/
theorem actual_outer_root_family_normalization_M0 {N M V x eps : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hNx : N ≤ x) (hMV : M * V ≤ x) (heps : 0 ≤ eps)
    (g : ArithmeticFunction ℂ) (J : ℕ) (hJ : J ≤ sieveDimension)
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ J)
    (C : Finset ℕ) (S : ℕ) (hS : 0 < S) (hC : C ⊆ Ico S (2 * S))
    (hSN : ((2 * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (HU j B : ℕ) (hB : 0 < B) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors HU j).length B)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (U : Finset ℕ) (hU : ∀ u ∈ U, 0 < u ∧ (u : ℝ) ≤ 4 * M)
    (hMN : 4 * M ≤ N ^ (3 : ℕ)) (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) *
      (∑ u ∈ U, ‖(hbBoxLeft HU j box selection u : ℂ)‖ ^ 2) *
      (x * V / S * eps) ≤
      4 * x ^ 2 * Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ)) * eps := by
  have hG := UnitZero.squarefree_outer_mass_M0 hN g J hJ hg C S hS hC hSN
  have hA := UnitZero.hb_left_outer_mass_M0 hN hM HU j B hB hj hj4 box hbox selection U hU hMN hBN
  have hSn : (0 : ℝ) < S := by exact_mod_cast hS
  have hG' : (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) ≤
      2 * (S : ℝ) * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hG
  have hh := root_family_first_cauchy_normalization hSn hM hV
    ((Threshold.pos_of_quarter_le hN).le.trans hNx) (by positivity) (by positivity)
    (Real.exp_nonneg _) heps hG' hA hMV
  simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hh

end
end Erdos287.ClassicalDI.SharedShort.HB
