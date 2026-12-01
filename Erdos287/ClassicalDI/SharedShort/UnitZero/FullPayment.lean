import Erdos287.ClassicalDI.SharedShort.UnitZero.SmallPayment
import Erdos287.ClassicalDI.SharedShort.UnitZero.LargePayment
import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.FullMass

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem typeIISharedZeroPhysicalLabelMass_M0 {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (hVN : 2 * V ≤ N ^ (3 : ℕ))
    (F S Smax A₁ A₂ R₁ R₂ J r rPhi : ℕ) (hF : 0 < F) (hS : 0 < S)
    (C : Finset ℕ) (hC : C ⊆ Icc 1 Smax) (hCS : ∀ s ∈ C, S ≤ s)
    (hSV : (S : ℝ) ≤ V * N ^ (-(1 / 20000000000 : ℝ)))
    (hlogF : Real.log F ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) (hJ : J ≤ sieveDimension)
    (hSmax : (Smax : ℝ) ≤ N ^ (3 : ℕ))
    (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ)) (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hR₁ : (R₁ : ℝ) ≤ N ^ (3 : ℕ)) (hR₂ : (R₂ : ℝ) ≤ N ^ (3 : ℕ))
    {M w : ℝ} (hM : 0 ≤ M) (hw : 0 < w) (L R : ℝ) :
    typeIISharedZeroPhysicalLabelMass F A₁ A₂ R₁ R₂ (sieveDimension + 2) J rPhi r
      ⌊2 * V⌋₊ C M w L R (hbRawShortColumn U j a box selection) ≤
      M * V ^ 2 / ((F : ℝ) * S) *
        (Real.exp (-Real.sqrt (Real.log N) / 8) + N ^ (-(1 / 40000000000 : ℝ))) := by
  let H := ⌊V * Real.exp (-(3 * Real.sqrt (Real.log N)))⌋₊
  have hV0 := (Real.exp_pos _).trans_le hVlower
  have hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt (Real.log N)) := by
    simpa only [H, neg_mul] using (Nat.floor_le
      (by positivity : 0 ≤ V * Real.exp (-(3 * Real.sqrt (Real.log N)))))
  rw [typeIISharedZeroPhysicalLabelMass_split F A₁ A₂ R₁ R₂ _ J H]
  apply (add_le_add
    (typeIISharedSmallZeroLabelMass_M0 hk U j a box selection e hmax hN hVlower hVupper
      hprod hbox hVN H hH F S A₁ A₂ R₁ R₂ J r rPhi hF hS C hCS hlogF hJ hA₁ hA₂ hR₁ hR₂
        hw hM L R)
    (typeIISharedLargeZeroLabelMass_M0 hk U j a box selection e hmax hN hVlower hVupper
      hprod hVN F S Smax A₁ A₂ R₁ R₂ J r rPhi hF hS C hC hSV hlogF hJ hSmax hA₁ hA₂ hR₁ hR₂
        hM w L R)).trans_eq
  ring

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
