import Erdos287.ClassicalDI.SharedShort.Mobius.Frequency
import Erdos287.ClassicalDI.SharedShort.RootFamily

namespace Erdos287.ClassicalDI.SharedShort.Mobius
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualCutoffFamily (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (C V : Finset ℕ) (beta : ℕ → ℂ) (B : ℕ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) : ℂ :=
  ∑ ell ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ell : ℂ) *
    actualRootFamily P hN (fun _ => f) C V beta
      (fun s i z m k => (mask s i z m k ∧ s.Coprime (Native.actualSharedFixedModulus i z)) ∧
        ell ∣ i.1.val.2 * z.1.val.2 ∧ ell ∣ s) rPhi r hM w L R

def actualRemainderFamily (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (C V : Finset ℕ) (beta : ℕ → ℂ) (B : ℕ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) : ℂ :=
  ∑ s ∈ C, sharedShortWeightedPairProductNonzeroFamily
    (ι := Dispersion.ActualDensityRoot A e N Aux WF s)
    Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN f) V beta
    (fun i z m k => mask s i z m k ∧ s.Coprime (Native.actualSharedFixedModulus i z))
    (fun i z => sharedShortMobiusRemainder (B * B) s (i.1.val.2 * z.1.val.2)) rPhi r hM w L R

/-- The original coprime WF root family with its complete Möbius remainder. -/
theorem actualRootFamily_moebius (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (C V : Finset ℕ) (beta : ℕ → ℂ) (B : ℕ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    actualRootFamily P hN (fun s => coprimeWFFactor f s) C V beta mask rPhi r hM w L R =
      actualCutoffFamily P hN f C V beta B mask rPhi r hM w L R +
        actualRemainderFamily P hN f C V beta B mask rPhi r hM w L R := by
  unfold actualRootFamily actualCutoffFamily actualRemainderFamily
  simp_rw [actualShared_coprimeWF_nonzero_moebius P hN f B]
  rw [sum_add_distrib, sum_comm]
  congr 1
  apply sum_congr rfl
  intro ell hell
  unfold actualRootFamily
  rw [mul_sum]

end
end Erdos287.ClassicalDI.SharedShort.Mobius
