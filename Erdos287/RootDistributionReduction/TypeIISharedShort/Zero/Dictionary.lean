import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.Physical
import Erdos287.RootDistributionReduction.PrefixZeroMode.PhysicalClassMax
import Mathlib.Algebra.GCDMonoid.Nat

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIIShared_physical_class_max_eq (rPhi r Mshort A B s : ℕ)
    (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ) (α β : ℕ → ℂ) :
    physicalProductRatioClassMax rPhi r Mshort w₁ L₁ R₁ w₂ L₂ R₂ longScale α β (A * s) (B * s) =
      typeIISharedShortPhysicalClassMax rPhi r Mshort A B (Nat.gcd A B) s
        w₁ L₁ R₁ w₂ L₂ R₂ longScale α β := by
  unfold physicalProductRatioClassMax physicalProductRatioError
    typeIISharedShortPhysicalClassMax typeIISharedShortPhysicalError
  rw [Nat.gcd_mul_right]
  rfl

theorem typeIIShared_physical_prefactor (A B s : ℕ) (M : ℝ) :
    M / (Nat.lcm (A * s) (B * s) : ℝ) = M / ((s : ℝ) * Nat.lcm A B) := by
  rw [Nat.lcm_mul_right, Nat.cast_mul]
  congr 1
  ring

theorem typeIIShared_physical_self_common_short {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H J : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (A B S r rPhi : ℕ) (hA : 0 < A) (hB : 0 < B) (hS : 0 < S)
    (T : Finset ℕ) (hTS : ∀ s ∈ T, S ≤ s) (hTH : ∀ s ∈ T, Nat.gcd A B * s ≤ H)
    {w₁ w₂ longScale : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hscale : 0 ≤ longScale)
    (L₁ R₁ L₂ R₂ : ℝ) :
    (∑ s ∈ T, (s.divisors.card : ℝ) ^ J / (Nat.lcm (A * s) (B * s) : ℝ) *
      physicalProductRatioClassMax rPhi r ⌊2 * V⌋₊ w₁ L₁ R₁ w₂ L₂ R₂ longScale
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection) (A * s) (B * s)) ≤
      (5 / ((S : ℝ) * Nat.lcm A B)) * Real.sqrt
        (108 * (B.divisors.card : ℝ) ^ 2 * V ^ 4 * (2 + v) ^ 65552 *
          (1 + Real.log H) ^ (2 ^ (2 * J + 1)) * Real.exp (-Real.sqrt v / 2)) := by
  simpa only [typeIIShared_physical_prefactor, typeIIShared_physical_class_max_eq] using
    typeIISharedShortPhysicalClassMax_self_bound hk U j a box selection e hmax hv hVlower hVupper
      hprod hbox H J hH A B (Nat.gcd A B) (Nat.lcm A B) S r rPhi hB
      (Nat.gcd_pos_of_pos_left B hA) (Nat.lcm_pos hA hB) hS T hTS hTH hw₁ hw₂ hscale L₁ R₁ L₂ R₂

end
end Erdos287.PairPrimeMoment
