import Erdos287.ClassicalDI.SharedShort.RootFamily

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  pairProductSchwartz

/-- Exact restriction to the support of the same original short column. -/
theorem pairFrequency_restrict_column {ι : Type*} [Fintype ι]
    (q c : ι → ℕ) [∀ i, NeZero (q i)] (C : ι → ℂ)
    (V Ns : Finset ℕ) (hNV : Ns ⊆ V) (β : ℕ → ℂ)
    (hβ : ∀ k ∈ V, k ∉ Ns → β k = 0) (mask : ι → ι → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) (h : ℤ) :
    typeIISharedPairProductFrequencyFamily q c C V β mask rPhi r hM w L R h =
      typeIISharedPairProductFrequencyFamily q c C Ns β mask rPhi r hM w L R h := by
  unfold typeIISharedPairProductFrequencyFamily
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro z hz
  let F (m k : ℕ) : ℂ := if mask i z m k then
    (C i * star (C z)) * (β m * star (β k)) *
      pairDispersionFrequency (true, true) (pairProductSchwartz rPhi r hM w L R w L R m k)
        (q i) (q z) (c i) (c z) m k h else 0
  change (∑ m ∈ V, ∑ k ∈ V, F m k) = ∑ m ∈ Ns, ∑ k ∈ Ns, F m k
  symm
  calc
    _ = ∑ m ∈ Ns, ∑ k ∈ V, F m k := by
      apply sum_congr rfl
      intro m hm
      apply sum_subset hNV
      intro k hk hnot
      dsimp only [F]
      simp only [hβ k hk hnot, star_zero, mul_zero, zero_mul, ite_self]
    _ = _ := by
      apply sum_subset hNV
      intro m hm hnot
      apply sum_eq_zero
      intro k hk
      dsimp only [F]
      simp only [hβ m hm hnot, zero_mul, mul_zero, ite_self]

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

/-- Canonical HB carriers and original HB annuli give the same entire root family. -/
theorem actualRootFamily_restrict_column
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ℕ → ArithmeticFunction ℂ) (C V Ns : Finset ℕ) (hNV : Ns ⊆ V) (β : ℕ → ℂ)
    (hβ : ∀ k ∈ V, k ∉ Ns → β k = 0)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N Aux WF s →
      Dispersion.ActualDensityRoot A e N Aux WF s → ℕ → ℕ → Prop)
    (rPhi r : ℕ) {M : ℝ} (hM : 0 < M) (w L R : ℝ) :
    actualRootFamily P hN f C V β mask rPhi r hM w L R =
      actualRootFamily P hN f C Ns β mask rPhi r hM w L R := by
  rw [actualRootFamily_poisson, actualRootFamily_poisson]
  apply sum_congr rfl
  intro s hs
  apply tsum_congr
  intro h
  split_ifs
  · rfl
  · exact pairFrequency_restrict_column _ _ _ V Ns hNV β hβ (mask s) rPhi r hM w L R h

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
