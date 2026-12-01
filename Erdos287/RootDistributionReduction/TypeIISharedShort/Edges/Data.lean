import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic

namespace Erdos287.PairPrimeMoment

inductive SharedOverlapEdge where
  | rr
  | qr
  | rq

def typeIISharedQuotientOverlapBad (Y : ℝ) (m n r₁ r₂ : ℕ) : Prop :=
  m ≠ n ∧ Y < (r₁.gcd r₂ : ℝ)

def typeIISharedOverlapEdgeMask (edge : SharedOverlapEdge) (Y : ℝ)
    (p q : ℕ × ℕ) (m n : ℕ) : Prop :=
  match edge with
  | .rr => typeIISharedQuotientOverlapBad Y m n p.2 q.2
  | .qr => Y < (p.1.gcd q.2 : ℝ)
  | .rq => Y < (p.2.gcd q.1 : ℝ)

end Erdos287.PairPrimeMoment
