import Erdos287.ClassicalDI.SharedShort.UnitMixed.Source

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux T : Finset ℕ}

theorem actualRootFamily_true_eq_tt (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ)
    (C V : Finset ℕ) (β : ℕ → ℂ) (rPhi r : ℕ)
    {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := T)
      P hN f C V β (fun _ _ _ _ _ => True) rPhi r hM w L R =
    ∑ s ∈ C, actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
      (true, true) P hN (f s) rPhi r hM w L R V β := by
  rw [actualRootFamily_poisson]
  apply sum_congr rfl
  intro s hs
  unfold actualSharedPairTermNonzero
  apply tsum_congr
  intro h
  split_ifs
  · rfl
  · exact (actualPairCarrierTT_eq_family P hN (f s) rPhi r hM w L R V β h).symm

/-- Exact original unit nonzero source, preserving the complete short-family aggregation. -/
theorem actualUnitNonzero_eq_rootFamily_four (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ)
    (C V : Finset ℕ) (β : ℕ → ℂ) (rPhi r : ℕ)
    {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    (∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else actualPairCarrierUnitFrequency
      (A := A) (e := e) (S := Aux) (T := T) (short := s)
      P hN (f s) rPhi r hM w L R V β h) =
    actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := T)
      P hN f C V β (fun _ _ _ _ _ => True) rPhi r hM w L R -
    (∑ s ∈ C, actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
      (true, false) P hN (f s) rPhi r hM w L R V β) -
    (∑ s ∈ C, actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
      (false, true) P hN (f s) rPhi r hM w L R V β) +
    ∑ s ∈ C, actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
      (false, false) P hN (f s) rPhi r hM w L R V β := by
  rw [actualRootFamily_true_eq_tt]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  exact actualPairCarrierUnitNonzero_four_terms P hN (f s) rPhi r hM w L R V β

theorem actualUnitNonzero_sub_rootFamily_norm (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ℕ → ArithmeticFunction ℂ)
    (C V : Finset ℕ) (β : ℕ → ℂ) (rPhi r : ℕ)
    {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    ‖(∑ s ∈ C, ∑' h : ℤ, if h = 0 then 0 else actualPairCarrierUnitFrequency
      (A := A) (e := e) (S := Aux) (T := T) (short := s)
      P hN (f s) rPhi r hM w L R V β h) -
      actualRootFamily (A := A) (e := e) (Aux := Aux) (WF := T)
        P hN f C V β (fun _ _ _ _ _ => True) rPhi r hM w L R‖ ≤
      ∑ s ∈ C, actualSharedNonSquareMass (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
        P hN (f s) rPhi r hM w L R V β := by
  let F (mode : Bool × Bool) := ∑ s ∈ C, actualSharedPairTermNonzero
    (A := A) (e := e) (Aux := Aux) (T := T) (s := s) mode P hN (f s) rPhi r hM w L R V β
  have he := actualUnitNonzero_eq_rootFamily_four (A := A) (e := e) (Aux := Aux) (T := T) P hN f C V β rPhi r hM w L R
  rw [he]
  have hn (t a b c : ℂ) : ‖t - a - b + c - t‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    rw [show t - a - b + c - t = -a - b + c by ring]
    calc
      _ ≤ ‖-a - b‖ + ‖c‖ := norm_add_le _ _
      _ ≤ (‖-a‖ + ‖b‖) + ‖c‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = _ := by rw [norm_neg]
  apply (hn _ (F (true, false)) (F (false, true)) (F (false, false))).trans
  have hsum (mode : Bool × Bool) : ‖F mode‖ ≤ ∑ s ∈ C,
      ‖actualSharedPairTermNonzero (A := A) (e := e) (Aux := Aux) (T := T) (s := s)
        mode P hN (f s) rPhi r hM w L R V β‖ := norm_sum_le _ _
  apply (add_le_add (add_le_add (hsum (true, false)) (hsum (false, true))) (hsum (false, false))).trans_eq
  simp only [actualSharedNonSquareMass, actualSharedPairTermNonzero, sum_add_distrib]

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
