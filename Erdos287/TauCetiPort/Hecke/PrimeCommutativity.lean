/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.PrimeAction

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

theorem upperSum_comp_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (f : UpperHalfPlane → ℂ) :
    upperSum hq (upperSum hp f) = fun z =>
      ∑ k : Fin (p * q), f (upperReal (Nat.mul_pos hp hq) (k : ℕ) • z) := by
  funext z
  calc
    _ = ∑ i : Fin p, ∑ j : Fin q, f (upperReal hp (i : ℕ) • (upperReal hq (j : ℕ) • z)) := by
      simp only [upperSum]
      exact Finset.sum_comm
    _ = ∑ t : Fin p × Fin q,
        f (upperReal (Nat.mul_pos hp hq) (finProdFinEquiv t : ℕ) • z) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [upperReal_comp hp hq]
      change f (upperReal (Nat.mul_pos hp hq) ((j : ℕ) + (q : ℤ) * (i : ℕ)) • z) =
        f (upperReal (Nat.mul_pos hp hq) (((j : ℕ) + q * (i : ℕ) : ℕ) : ℤ) • z)
      push_cast
      rfl
    _ = _ := finProdFinEquiv.sum_comp (fun k : Fin (p * q) =>
      f (upperReal (Nat.mul_pos hp hq) (k : ℕ) • z))

theorem upperSum_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (f : UpperHalfPlane → ℂ) :
    upperSum hp (upperSum hq f) = upperSum hq (upperSum hp f) := by
  have hcongr {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (he : m = n) :
      upperSum hm f = upperSum hn f := by
    subst n
    rfl
  have h1 : upperSum hp (upperSum hq f) = upperSum (Nat.mul_pos hq hp) f :=
    upperSum_comp_eq hq hp f
  have h2 : upperSum hq (upperSum hp f) = upperSum (Nat.mul_pos hp hq) f :=
    upperSum_comp_eq hp hq f
  exact h1.trans ((hcongr _ _ (Nat.mul_comm q p)).trans h2.symm)

/-- The actual unnormalised good-prime sum. -/
def primeFunction {p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  dilationFunction hp f z + upperSum hp f z

theorem primeFunction_const_mul {p : ℕ} (hp : 0 < p) (c : ℂ) (f : UpperHalfPlane → ℂ) :
    primeFunction hp (fun z => c * f z) = fun z => c * primeFunction hp f z := by
  funext z
  simp [primeFunction, dilationFunction, upperSum, Finset.mul_sum, mul_add]

/-- Coprime actual prime sums commute on translation-invariant functions. -/
theorem primeFunction_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ (t : ℤ) (z : UpperHalfPlane), f (realEmbedding (ModularGroup.T ^ t) • z) = f z) :
    primeFunction hp (primeFunction hq f) = primeFunction hq (primeFunction hp f) := by
  funext z
  have hc1 := congrFun (upperSum_dilationFunction hp hq hpq f hf) z
  have hc2 := congrFun (upperSum_dilationFunction hq hp hpq.symm f hf) z
  have huu := congrFun (upperSum_comm hp hq f) z
  simp only [upperSum, dilationFunction] at hc1 hc2 huu
  simp only [primeFunction, dilationFunction, upperSum, Finset.sum_add_distrib]
  rw [dilation_comm hq hp z, ← hc1, hc2, huu]
  ring

/-- The classical normalisation `p⁻¹ᐟ²` on the same actual functions. -/
def normalisedPrimeFunction {p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) : ℂ :=
  (Real.sqrt (p : ℝ) : ℂ)⁻¹ * primeFunction hp f z

theorem normalisedPrimeFunction_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ (t : ℤ) (z : UpperHalfPlane), f (realEmbedding (ModularGroup.T ^ t) • z) = f z) :
    normalisedPrimeFunction hp (normalisedPrimeFunction hq f) =
      normalisedPrimeFunction hq (normalisedPrimeFunction hp f) := by
  funext z
  unfold normalisedPrimeFunction
  rw [primeFunction_const_mul, primeFunction_const_mul]
  change (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ((Real.sqrt (q : ℝ) : ℂ)⁻¹ *
    primeFunction hp (primeFunction hq f) z) = _
  rw [primeFunction_comm hp hq hpq f hf]
  ring

end

end Erdos287.TauCetiPort.Hecke
