import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.SourceSets
import Erdos287.ClassicalDI.SharedShort.Frontend

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment Mobius.Transport
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def originalRetainedMask (x : ℝ) (s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m k : ℕ) : Prop :=
  actualRetainedMask (fun _ _ _ _ _ => True) (overlapCutoff x) (Deletion.shortGcdCutoff x) s i z m k

def orderedCutoffMask (x : ℝ) (ell s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m k : ℕ) : Prop :=
  ((originalRetainedMask x s i z m k ∧ s.Coprime (Native.actualSharedFixedModulus i z)) ∧
    ell ∣ i.1.val.2 * z.1.val.2 ∧ ell ∣ s) ∧ k < m

def orderedContextMask (x : ℝ) (ell s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m k : ℕ) : Prop :=
  ((Nat.gcd m k ≤ gcdBound x ∧ ell ∣ s) ∧ k < m ∧
    labelGate (retainedLabels x) ell i.1.val z.1.val) ∧ s.Coprime (Native.actualSharedFixedModulus i z)

theorem originalRetainedMask_swap (x : ℝ) (s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m k : ℕ) :
    originalRetainedMask x s z i k m ↔ originalRetainedMask x s i z m k := by
  unfold originalRetainedMask actualRetainedMask
  rw [typeIISharedTTRetainedMask_swap]

theorem originalRetainedMask_off (x : ℝ) (s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m k : ℕ)
    (h : originalRetainedMask x s i z m k) : m ≠ k := h.2.2.1

/-- Real retained short-gcd gates and the integer source coordinates are exactly the same mask. -/
theorem orderedCutoffMask_eq_context (x : ℝ) (ell s : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m k : ℕ) :
    orderedCutoffMask x ell s i z m k ↔ orderedContextMask x ell s i z m k := by
  have hh := retained_ordered_iff x i.1.val z.1.val m k
  unfold orderedCutoffMask orderedContextMask originalRetainedMask actualRetainedMask labelGate
  simp only [true_and]
  tauto

end
end Erdos287.ClassicalDI.SharedShort
