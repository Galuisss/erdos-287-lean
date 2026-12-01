import Erdos287.ClassicalDI.Moments145.Analytic.SingleWindow
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJointFinite
import Erdos287.ClassicalDI.SieveModel.Distribution

namespace Erdos287.ClassicalDI.Moments145.Analytic

noncomputable section

attribute [local irreducible] sieveDimension M0

theorem sourceMass_eq_smallJointPrimeSum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) :
    SieveModel.sourceMass A e N hN L R = SmallJoint.smallJointPrimeSum A e N hN L R := by
  classical
  unfold SieveModel.sourceMass SieveModel.sourceWeight SmallJoint.smallJointPrimeSum
    IntegerTemplate.singlePrimeMoment
  apply Finset.sum_congr rfl
  intro r hr
  change (if r ≡ 0 [MOD SieveModel.modulus A] then
      A.maynardWeight (SieveModel.jointSmallCoefficients A e N hN) r *
        A.primeIndicator (e (.inl 0)) r else 0) =
    (if r ≡ 0 [MOD SieveModel.modulus A] then
      A.maynardWeight (SieveModel.jointSmallCoefficients A e N hN) r else 0) *
        A.primeIndicator (e (.inl 0)) r
  split_ifs <;> simp_all

end

end Erdos287.ClassicalDI.Moments145.Analytic
