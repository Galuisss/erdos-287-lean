/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.Gamma0
public import Erdos287.TauCetiPort.Hecke.Composition

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open DoubleCoset MaassPoincare CuspNormalizer SpectralGap
open scoped MatrixGroups Pointwise

noncomputable section

/-- The real-double-coset sum agrees with every complete nonrepeating family. -/
theorem dilation_tsum_eq_of_rightCosets {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    {ι : Type*} [Fintype ι] (a : ι → SL(2, ℝ))
    (hcover : doubleCoset (widthDilation hp) (realGamma0 N) (realGamma0 N) =
      ⋃ i, MulOpposite.op (a i) • (realGamma0 N : Set SL(2, ℝ)))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (realGamma0 N : Set SL(2, ℝ)))
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ h ∈ realGamma0 N, ∀ z, f (h • z) = f z) (z : UpperHalfPlane) :
    ∑' q : LevelIndex N p, f (dilationRep hp q • z) = ∑ i, f (a i • z) := by
  letI : NeZero (N * p) := ⟨(Nat.mul_pos hN hp).ne'⟩
  letI : Fintype (LevelIndex N p) := Fintype.ofFinite _
  obtain ⟨φ, hφ, -⟩ := exists_bijective_coset_eq (realGamma0 N) (realGamma0 N)
    (widthDilation hp) (dilationRep hp)
    (dilation_doubleCoset_eq_iUnion hp) (dilationRep_coset_injective hp)
  letI : Fintype (RightIndex (realGamma0 N) (realGamma0 N) (widthDilation hp)) :=
    Fintype.ofEquiv (LevelIndex N p) (Equiv.ofBijective φ hφ)
  have he := weightZeroSum_eq_of_rightCosets (realGamma0 N) (realGamma0 N) (widthDilation hp)
    (dilationRep hp) a (dilation_doubleCoset_eq_iUnion hp) (dilationRep_coset_injective hp)
      hcover hinj f hf
  simpa only [tsum_fintype, weightZeroSum] using congrFun he z

end

end Erdos287.TauCetiPort.Hecke
