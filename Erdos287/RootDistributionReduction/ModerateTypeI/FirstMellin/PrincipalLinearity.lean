import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActualTruncation
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Rows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap

 theorem typeIFirstRootPrincipal_coeff_mul {ι : Type*} (S : Finset ι) (C : ι → ℂ) (ψ : 𝓢(ℝ, ℂ))
    (Q : ℕ) [NeZero Q] (c : ι → ℕ) (H : ℝ) (v : ℕ) (z : ℂ) :
    typeIFirstRootPrincipal S (fun a ↦ z * C a) ψ Q c H v =
      z * typeIFirstRootPrincipal S C ψ Q c H v := by
  unfold typeIFirstRootPrincipal
  simp only [mul_sum, mul_assoc]

attribute [local irreducible] sieveDimension M26 DICutoff.order

 theorem actualUnitSplitLabelPrincipal_sf_scaling {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (s aux r v : ℕ) (z : ℂ)
    (hf : squarefreeArithmeticFactor g r = z * squarefreeArithmeticFactor f r) :
    actualUnitSplitLabelPrincipal A e N hN g ψ H s aux r v =
      z * actualUnitSplitLabelPrincipal A e N hN f ψ H s aux r v := by
  classical
  unfold actualUnitSplitLabelPrincipal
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
    rw [he, typeIFirstRootPrincipal_coeff_mul]
  · simp only [dite_eq_right h, mul_zero]

 theorem actualUnitSplitLabelPrincipal_twist {n q : ℕ} [NeZero q] (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (m : ZMod q) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (s aux r v : ℕ) :
    actualUnitSplitLabelPrincipal A e N hN (additiveWFTwist f m) ψ H s aux r v =
      ZMod.stdAddChar (m * (r : ZMod q)) * actualUnitSplitLabelPrincipal A e N hN f ψ H s aux r v := by
  apply actualUnitSplitLabelPrincipal_sf_scaling
  change (if Squarefree r then f r * ZMod.stdAddChar (m * (r : ZMod q)) else 0) =
    ZMod.stdAddChar (m * (r : ZMod q)) * (if Squarefree r then f r else 0)
  split_ifs <;> ring

 def divisibleWFFactor (f : ArithmeticFunction ℂ) (d : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun r ↦ if d ∣ r then f r else 0, by split_ifs <;> simp only [ArithmeticFunction.map_zero]⟩

 theorem divisibleWFFactor_twist_scaled {q : ℕ} [NeZero q] (f : ArithmeticFunction ℂ)
    (m : ZMod q) (d r : ℕ) :
    squarefreeArithmeticFactor (additiveWFTwist (divisibleWFFactor f d) m) (d * r) =
      squarefreeArithmeticFactor (additiveWFTwist f m) (d * r) := by
  change (if Squarefree (d * r) then
    (if d ∣ d * r then f (d * r) else 0) * ZMod.stdAddChar (m * ((d * r : ℕ) : ZMod q)) else 0) = _
  rw [ite_eq_left (dvd_mul_right d r)]
  rfl

 theorem actualUnitSplitLabelPrincipal_interval_majorant {n q : ℕ} [NeZero q] (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (s aux v L R : ℕ)
    (hs : 0 < s) (hLR : L ≤ R) (hR : R < q) (T : Finset ℕ) (hT : ∀ r ∈ T, r < q) :
    ‖∑ r ∈ T, if L < r * s ∧ r * s ≤ R then
      actualUnitSplitLabelPrincipal A e N hN f ψ H s aux r v else 0‖ ^ 2 ≤
      (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ‖∑ r ∈ T, actualUnitSplitLabelPrincipal A e N hN (additiveWFTwist f m) ψ H s aux r v‖ ^ 2 := by
  have h := moving_product_row_sq_le (q := q) T (fun _ ↦ (1 : ℂ))
    (fun _ r ↦ actualUnitSplitLabelPrincipal A e N hN f ψ H s aux r v) hLR hs hR hT
  simpa only [one_mul, Nat.mul_comm, actualUnitSplitLabelPrincipal_twist] using h

end

end Erdos287.PairPrimeMoment
