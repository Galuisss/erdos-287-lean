import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualMellin
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PrincipalLinearity
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Rows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap

 theorem typeIFirstRootFourierModel_coeff_mul {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v order : ℕ) (M τ : ℝ) (z : ℂ) :
    typeIFirstRootFourierModel S (fun a ↦ z * C a) Q c H v order M τ =
      z * typeIFirstRootFourierModel S C Q c H v order M τ := by
  unfold typeIFirstRootFourierModel
  simp only [mul_sum, mul_assoc]

attribute [local irreducible] sieveDimension M26 DICutoff.order

 theorem actualUnitSplitLabelFourierModel_sf_scaling {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (order : ℕ) (M τ H : ℝ) (s aux r v : ℕ) (z : ℂ)
    (hf : squarefreeArithmeticFactor g r = z * squarefreeArithmeticFactor f r) :
    actualUnitSplitLabelFourierModel A e N hN g order M τ H s aux r v =
      z * actualUnitSplitLabelFourierModel A e N hN f order M τ H s aux r v := by
  classical
  unfold actualUnitSplitLabelFourierModel
  by_cases h : actualPoissonLabelGood A e N s aux r
  · simp only [dite_eq_left h]
    have he : retainedRootWFWeight A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) g aux r h.2.1 =
        fun a ↦ z * retainedRootWFWeight A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f aux r h.2.1 a := by
      funext a
      unfold retainedRootWFWeight
      rw [hf]
      ring
    rw [he, typeIFirstRootFourierModel_coeff_mul]
  · simp only [dite_eq_right h, mul_zero]

 theorem actualUnitSplitLabelFourierModel_twist {n q : ℕ} [NeZero q] (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (m : ZMod q) (order : ℕ) (M τ H : ℝ) (s aux r v : ℕ) :
    actualUnitSplitLabelFourierModel A e N hN (additiveWFTwist f m) order M τ H s aux r v =
      ZMod.stdAddChar (m * (r : ZMod q)) * actualUnitSplitLabelFourierModel A e N hN f order M τ H s aux r v := by
  apply actualUnitSplitLabelFourierModel_sf_scaling
  change (if Squarefree r then f r * ZMod.stdAddChar (m * (r : ZMod q)) else 0) =
    ZMod.stdAddChar (m * (r : ZMod q)) * (if Squarefree r then f r else 0)
  split_ifs <;> ring

 theorem actualUnitSplitLabelFourierModel_divisibility {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (d order : ℕ) (M τ H : ℝ) (s aux r v : ℕ) :
    actualUnitSplitLabelFourierModel A e N hN (divisibleWFFactor f d) order M τ H s aux r v =
      if d ∣ r then actualUnitSplitLabelFourierModel A e N hN f order M τ H s aux r v else 0 := by
  classical
  by_cases hd : d ∣ r
  · have he : squarefreeArithmeticFactor (divisibleWFFactor f d) r =
        (1 : ℂ) * squarefreeArithmeticFactor f r := by
      change (if Squarefree r then (if d ∣ r then f r else 0) else 0) = _
      simp only [ite_eq_left hd, one_mul]
      rfl
    simpa only [ite_eq_left hd, one_mul] using
      actualUnitSplitLabelFourierModel_sf_scaling A e N hN f (divisibleWFFactor f d) order M τ H s aux r v 1 he
  · have he : squarefreeArithmeticFactor (divisibleWFFactor f d) r =
        (0 : ℂ) * squarefreeArithmeticFactor f r := by
      change (if Squarefree r then (if d ∣ r then f r else 0) else 0) = _
      simp only [ite_eq_right hd, ite_self, zero_mul]
    simpa only [ite_eq_right hd, zero_mul] using
      actualUnitSplitLabelFourierModel_sf_scaling A e N hN f (divisibleWFFactor f d) order M τ H s aux r v 0 he

 theorem actualUnitSplitLabelFourierModel_interval_majorant {n q : ℕ} [NeZero q] (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M τ H : ℝ) (s aux v L R : ℕ)
    (hs : 0 < s) (hLR : L ≤ R) (hR : R < q) (T : Finset ℕ) (hT : ∀ r ∈ T, r < q) :
    ‖∑ r ∈ T, if L < r * s ∧ r * s ≤ R then
      actualUnitSplitLabelFourierModel A e N hN f order M τ H s aux r v else 0‖ ^ 2 ≤
      (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ‖∑ r ∈ T, actualUnitSplitLabelFourierModel A e N hN (additiveWFTwist f m) order M τ H s aux r v‖ ^ 2 := by
  have h := moving_product_row_sq_le (q := q) T (fun _ ↦ (1 : ℂ))
    (fun _ r ↦ actualUnitSplitLabelFourierModel A e N hN f order M τ H s aux r v) hLR hs hR hT
  simpa only [one_mul, Nat.mul_comm, actualUnitSplitLabelFourierModel_twist] using h

end

end Erdos287.PairPrimeMoment
