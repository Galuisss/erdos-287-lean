import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Carriers
import Erdos287.DIPoisson.Truncation
import Mathlib.Data.Int.Lemmas

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical

def sharedShortUniformProductLevels (V : ℕ) : Finset ℕ := Icc (V ^ 2) (4 * V ^ 2)
def sharedShortUniformJoinedLevels (Q V : ℕ) : Finset ℕ := Icc 1 (8 * Q * V ^ 2)
def sharedShortUniformDifferenceHeight (a : ℤ) (Kt V Y : ℕ) : ℕ := 2 * a.natAbs * Kt * V * Y
 def sharedShortUniformFrequencies (a : ℤ) (Kt V Y : ℕ) : Finset ℤ :=
  DIPoisson.finiteFrequencies (sharedShortUniformDifferenceHeight a Kt V Y)

theorem sharedShortUniformProductLevels_support (Ns : Finset ℕ) (V J : ℕ) (hNs : Ns ⊆ Ico V (2 * V))
    (p : ℕ × ℕ) (hp : p ∈ typeIISharedPairs Ns J) : p.1 * p.2 ∈ sharedShortUniformProductLevels V := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  have h₁' := mem_Ico.mp (hNs h₁)
  have h₂' := mem_Ico.mp (hNs h₂)
  apply mem_Icc.mpr
  constructor
  · simpa only [pow_two] using Nat.mul_le_mul h₁'.1 h₂'.1
  · have he := Nat.mul_le_mul h₁'.2.le h₂'.2.le
    nlinarith only [he]

theorem sharedShortUniformJoinedLevels_support (Qs : Finset ℕ) (Q V : ℕ) (hQ : 0 < Q) (hV : 0 < V)
    (hQs : Qs ⊆ Ico Q (2 * Q)) (q : ℕ) (hq : q ∈ Qs) (k : ℕ) (hk : k ∈ sharedShortUniformProductLevels V) :
    q * k ∈ sharedShortUniformJoinedLevels Q V := by
  have hq' := mem_Ico.mp (hQs hq)
  have hk' := mem_Icc.mp hk
  apply mem_Icc.mpr
  constructor
  · exact Nat.mul_pos (hQ.trans_le hq'.1) ((Nat.pow_pos hV).trans_le hk'.1)
  · have he := Nat.mul_le_mul hq'.2.le hk'.2
    nlinarith only [he]

theorem sharedShortUniformDeterminant_bound (Ns Hs : Finset ℕ) (V Y D J : ℕ)
    (hNs : Ns ⊆ Ico V (2 * V)) (hHs : Hs ⊆ Icc 1 Y)
    (p hp : ℕ × ℕ) (hpN : p ∈ typeIISharedPairs Ns D) (hpH : hp ∈ typeIISharedPairs Hs J) :
    (typeIISharedDeterminant p.1 p.2 hp).natAbs ≤ 2 * V * Y := by
  obtain ⟨hn₁, hn₂⟩ := mem_product.mp (mem_filter.mp hpN).1
  obtain ⟨hh₁, hh₂⟩ := mem_product.mp (mem_filter.mp hpH).1
  have h₁ := Nat.mul_le_mul (mem_Icc.mp (hHs hh₁)).2 (mem_Ico.mp (hNs hn₂)).2.le
  have h₂ := Nat.mul_le_mul (mem_Icc.mp (hHs hh₂)).2 (mem_Ico.mp (hNs hn₁)).2.le
  have h₁' : hp.1 * p.2 ≤ 2 * V * Y := by nlinarith only [h₁]
  have h₂' : hp.2 * p.1 ≤ 2 * V * Y := by nlinarith only [h₂]
  simpa only [typeIISharedDeterminant, ← Int.natCast_mul] using Int.natAbs_coe_sub_coe_le_of_le h₁' h₂'

theorem sharedShortUniformFrequencies_support (Ns Hs : Finset ℕ) (Kt V Y D J t : ℕ) (a : ℤ)
    (hNs : Ns ⊆ Ico V (2 * V)) (hHs : Hs ⊆ Icc 1 Y) (ht : t ∈ Icc 1 Kt)
    (p hp : ℕ × ℕ) (hpN : p ∈ typeIISharedPairs Ns D) (hpH : hp ∈ typeIISharedPairs Hs J) :
    (a * t) * typeIISharedDeterminant p.1 p.2 hp ∈ sharedShortUniformFrequencies a Kt V Y := by
  rw [sharedShortUniformFrequencies, DIPoisson.mem_finiteFrequencies]
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  calc
    _ ≤ (a.natAbs * Kt) * (2 * V * Y) := Nat.mul_le_mul
      (Nat.mul_le_mul_left a.natAbs (mem_Icc.mp ht).2) (sharedShortUniformDeterminant_bound Ns Hs V Y D J hNs hHs p hp hpN hpH)
    _ = _ := by unfold sharedShortUniformDifferenceHeight; ring

end
end Erdos287.PairPrimeMoment
