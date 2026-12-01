import Erdos287.RootDistributionReduction.TypeIICoefficients
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ScaleIndex

namespace Erdos287.PairPrimeMoment

open SinglePrimeMoment BFMCoefficients TypeIIDeletions

theorem typeIIShared_scaledRootPairLabelCoefficient {k n : ℕ}
    (A : IntegerTemplate k) (U : ℕ) (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (z : Index) (d : LabelRole → ℕ) :
    scaledRootPairLabelCoefficient A U e lam f
      (typeIISharedScaleIndex (A.primeSlopes (e (.inl 1))) z) d =
      rootPairLabelCoefficient A U e lam f z.2.1 z.1 z.2.2.1 z.2.2.2 d := by
  classical
  simp only [scaledRootPairLabelCoefficient, typeIISharedScaleIndex,
    dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ (A.primeSlopes_pos _)]

end Erdos287.PairPrimeMoment
