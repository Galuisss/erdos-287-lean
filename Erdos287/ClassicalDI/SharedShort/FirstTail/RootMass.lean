import Erdos287.ClassicalDI.SharedShort.RootFamily
import Erdos287.ClassicalDI.TypeI.Plain
import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.FiniteSize

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- All original auxiliary roots are summed before the elementary Fourier-tail payment. -/
theorem actual_root_norm_mass_M0 {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {short : ℕ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ)) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N) :
    (∑ i : Dispersion.ActualDensityRoot A e N Aux WF short, ‖actualPairCarrierRootWeight P hN f i‖) ≤ N := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hA : (Aux.card : ℝ) ≤ N ^ (2 * δ) :=
    typeIIShared_card_le_real_cap Aux (by positivity) (fun a ha =>
      TypeI.retainedLabelCarrier_bounds e (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (hAux ha))
  have hW : (WF.card : ℝ) ≤ N ^ (27 / 50 : ℝ) :=
    typeIIShared_card_le_real_cap WF (by positivity) (fun r hr => typeIWFCarrier_bounds hN0 (hWF hr))
  have hcard : ((Dispersion.actualDensityLabels A e N Aux WF short).card : ℝ) ≤
      (Aux.card : ℝ) * WF.card := by
    have hh := card_le_card (filter_subset (fun p : ℕ × ℕ => Dispersion.poissonLabelGood A e N short p.1 p.2) (Aux ×ˢ WF))
    simpa only [Dispersion.actualDensityLabels, card_product, Nat.cast_mul] using
      (show ((Dispersion.actualDensityLabels A e N Aux WF short).card : ℝ) ≤ ((Aux ×ˢ WF).card : ℝ) by exact_mod_cast hh)
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ l : Dispersion.ActualDensityLabel A e N Aux WF short, N ^ (2 * IntervalMean.v) := by
      apply sum_le_sum
      intro l hl
      apply actualPairCarrierRootWeight_root_l1 P hN f hf l
      have hr := (typeIWFCarrier_bounds hN0 (hWF (mem_product.mp (mem_filter.mp l.property).1).2)).2
      exact hr.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (27 / 50 : ℝ) ≤ (3 : ℕ))).trans_eq (Real.rpow_natCast N 3))
    _ = ((Dispersion.actualDensityLabels A e N Aux WF short).card : ℝ) * N ^ (2 * IntervalMean.v) := by simp
    _ ≤ ((Aux.card : ℝ) * WF.card) * N ^ (2 * IntervalMean.v) := by gcongr
    _ ≤ (N ^ (2 * δ) * N ^ (27 / 50 : ℝ)) * N ^ (2 * IntervalMean.v) := by gcongr
    _ = N ^ (2 * δ + 27 / 50 + 2 * IntervalMean.v) := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ, IntervalMean.v])
    _ = N := Real.rpow_one N

end
end Erdos287.ClassicalDI.SharedShort
