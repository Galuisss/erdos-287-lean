import Erdos287.ClassicalDI.SharedShort.Mobius.Family
import Erdos287.ClassicalDI.SharedShort.OrderedFamily

namespace Erdos287.ClassicalDI.SharedShort.Mobius
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

private theorem fixedModulus_swap {s : ℕ} (i z : Dispersion.ActualDensityRoot A e N Aux WF s) :
    Native.actualSharedFixedModulus z i = Native.actualSharedFixedModulus i z := by
  unfold Native.actualSharedFixedModulus Native.actualSharedOverlap
  rw [Nat.gcd_comm]

def actualOrderedCutoffFamily (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (C V : Finset ℕ) (beta : ℕ → ℂ) (B : ℕ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) : ℂ :=
  ∑ ell ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ell : ℂ) *
    actualRootFamily P hN (fun _ => f) C V beta
      (fun s i z m k => ((mask s i z m k ∧ s.Coprime (Native.actualSharedFixedModulus i z)) ∧
        ell ∣ i.1.val.2 * z.1.val.2 ∧ ell ∣ s) ∧ k < m) rPhi r hM w L R

/-- The finite-Möbius main family preserves exact off-diagonal conjugate symmetry. -/
theorem actualCutoffFamily_ordered (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (C V : Finset ℕ) (beta : ℕ → ℂ) (B : ℕ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (hsym : ∀ s ∈ C, ∀ i z m k, mask s z i k m ↔ mask s i z m k)
    (hoff : ∀ s ∈ C, ∀ i z m k, mask s i z m k → m ≠ k)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    actualCutoffFamily P hN f C V beta B mask rPhi r hM w L R =
      actualOrderedCutoffFamily P hN f C V beta B mask rPhi r hM w L R +
        star (actualOrderedCutoffFamily P hN f C V beta B mask rPhi r hM w L R) := by
  let raw := fun (ell s : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m k : ℕ) =>
    (mask s i z m k ∧ s.Coprime (Native.actualSharedFixedModulus i z)) ∧
      ell ∣ i.1.val.2 * z.1.val.2 ∧ ell ∣ s
  have hrawSym (ell : ℕ) : ∀ s ∈ C, ∀ i z m k, raw ell s z i k m ↔ raw ell s i z m k := by
    intro s hs i z m k
    dsimp only [raw]
    rw [hsym s hs i z m k, fixedModulus_swap, Nat.mul_comm z.1.val.2 i.1.val.2]
  have hrawOff (ell : ℕ) : ∀ s ∈ C, ∀ i z m k, raw ell s i z m k → m ≠ k := by
    intro s hs i z m k h
    exact hoff s hs i z m k h.1.1
  unfold actualCutoffFamily actualOrderedCutoffFamily
  calc
    _ = ∑ ell ∈ Icc 1 (B * B), (ArithmeticFunction.moebius ell : ℂ) *
        (actualRootFamily P hN (fun _ => f) C V beta
          (fun s i z m k => raw ell s i z m k ∧ k < m) rPhi r hM w L R +
        star (actualRootFamily P hN (fun _ => f) C V beta
          (fun s i z m k => raw ell s i z m k ∧ k < m) rPhi r hM w L R)) := by
      apply sum_congr rfl
      intro ell hell
      rw [actualRootFamily_ordered_of_off A e N hN P (fun _ => f) Aux WF C V beta
        (raw ell) (hrawSym ell) (hrawOff ell)]
    _ = _ := by
      simp_rw [mul_add]
      rw [sum_add_distrib, star_sum]
      congr 1
      apply sum_congr rfl
      intro ell hell
      rw [star_mul, star_intCast]
      exact mul_comm _ _

theorem actualCutoffFamily_ordered_norm (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (C V : Finset ℕ) (beta : ℕ → ℂ) (B : ℕ)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (hsym : ∀ s ∈ C, ∀ i z m k, mask s z i k m ↔ mask s i z m k)
    (hoff : ∀ s ∈ C, ∀ i z m k, mask s i z m k → m ≠ k)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    ‖actualCutoffFamily P hN f C V beta B mask rPhi r hM w L R‖ ≤
      2 * ‖actualOrderedCutoffFamily P hN f C V beta B mask rPhi r hM w L R‖ := by
  rw [actualCutoffFamily_ordered P hN f C V beta B mask hsym hoff]
  exact (norm_add_le _ _).trans_eq (by rw [norm_star]; ring)

end
end Erdos287.ClassicalDI.SharedShort.Mobius
