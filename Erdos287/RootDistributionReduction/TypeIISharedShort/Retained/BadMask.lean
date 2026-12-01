import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.Stage

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

def typeIISharedTTBadMask (stage : SharedTTRegion) (Y W : ℝ)
    (p q : ℕ × ℕ) (m n : ℕ) : Prop :=
  match stage with
  | .aux => Y < (Nat.gcd p.1 q.1 : ℝ)
  | .diagonal => m = n
  | .gcd => W < (Nat.gcd m n : ℝ)
  | .rr => typeIISharedOverlapEdgeMask .rr Y p q m n
  | .qr => typeIISharedOverlapEdgeMask .qr Y p q m n
  | .rq => typeIISharedOverlapEdgeMask .rq Y p q m n
  | .retained => False

theorem typeIISharedTTRegion_bad {stage : SharedTTRegion} {Y W : ℝ} {p q : ℕ × ℕ} {m n : ℕ}
    (hbad : stage ≠ .retained) (h : typeIISharedTTRegion Y W p q m n = stage) :
    typeIISharedTTBadMask stage Y W p q m n := by
  cases stage with
  | aux => exact typeIISharedTTRegion_aux h
  | diagonal => exact typeIISharedTTRegion_diagonal h
  | gcd => exact typeIISharedTTRegion_gcd h
  | rr => exact typeIISharedTTRegion_rr h
  | qr => exact typeIISharedTTRegion_qr h
  | rq => exact typeIISharedTTRegion_rq h
  | retained => exact (hbad rfl).elim

end
end Erdos287.PairPrimeMoment
