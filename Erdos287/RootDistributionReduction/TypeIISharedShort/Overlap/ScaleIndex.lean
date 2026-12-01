module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Sigma.Basic

@[expose] public section

namespace Erdos287.PairPrimeMoment

def typeIISharedScaleIndex (d : ℕ) (z : Σ _u : ℕ, Σ _s : ℕ, Σ _m : ℕ, ℕ) :
    Σ _u : ℕ, Σ _s : ℕ, Σ _m : ℕ, ℕ := ⟨d * z.1, z.2⟩

theorem typeIISharedScaleIndex_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (typeIISharedScaleIndex d) := by
  intro z w h
  have hu := congrArg (fun x : Σ _u : ℕ, Σ _s : ℕ, Σ _m : ℕ, ℕ => x.1) h
  have ht := congrArg (fun x : Σ _u : ℕ, Σ _s : ℕ, Σ _m : ℕ, ℕ => x.2) h
  change d * z.1 = d * w.1 at hu
  change z.2 = w.2 at ht
  exact Sigma.ext (Nat.eq_of_mul_eq_mul_left hd hu) (heq_of_eq ht)

end Erdos287.PairPrimeMoment
