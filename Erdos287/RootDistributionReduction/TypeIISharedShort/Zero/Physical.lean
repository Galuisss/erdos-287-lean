import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.Maximizers
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawShortPhysical

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Erdos287.RatioAverage

def typeIISharedShortPhysicalError (rPhi r Mshort A B g s : ℕ)
    (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ) (α β : ℕ → ℂ) (ρ : (ZMod (g * s))ˣ) : ℂ :=
  ∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * ratioError (Icc 1 Mshort) (Icc 1 Mshort)
    (fun n => if n.Coprime (A * s) then
      (typeILongCutoff r w₁ L₁ R₁ ((longScale * x) * n) : ℂ) * α n else 0)
    (fun n => if n.Coprime (B * s) then
      (typeILongCutoff r w₂ L₂ R₂ ((longScale * x) * n) : ℂ) * β n else 0) (g * s) ρ

def typeIISharedShortPhysicalClassMax (rPhi r Mshort A B g s : ℕ)
    (w₁ L₁ R₁ w₂ L₂ R₂ longScale : ℝ) (α β : ℕ → ℂ) : ℝ :=
  ⨆ ρ : (ZMod (g * s))ˣ,
    ‖typeIISharedShortPhysicalError rPhi r Mshort A B g s w₁ L₁ R₁ w₂ L₂ R₂ longScale α β ρ‖

theorem typeIISharedShortPhysicalClassMax_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) (α : ℕ → ℂ) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H J : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (hα : ∀ n ∈ Icc 1 ⌊2 * V⌋₊, ‖α n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (A B g L S r rPhi : ℕ) (hB : 1 ≤ B) (hg : 0 < g) (hL : 0 < L) (hS : 0 < S)
    (T : Finset ℕ) (hTS : ∀ s ∈ T, S ≤ s) (hTH : ∀ s ∈ T, g * s ≤ H)
    {w₁ w₂ longScale : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hscale : 0 ≤ longScale)
    (L₁ R₁ L₂ R₂ : ℝ) :
    (∑ s ∈ T, (s.divisors.card : ℝ) ^ J / ((s : ℝ) * L) *
      typeIISharedShortPhysicalClassMax rPhi r ⌊2 * V⌋₊ A B g s w₁ L₁ R₁ w₂ L₂ R₂ longScale
        α (hbRawShortColumn U j a box selection)) ≤
      (5 / ((S : ℝ) * L)) * Real.sqrt
        (108 * (B.divisors.card : ℝ) ^ 2 * V ^ 4 * (2 + v) ^ 65552 *
          (1 + Real.log H) ^ (2 ^ (2 * J + 1)) * Real.exp (-Real.sqrt v / 2)) := by
  classical
  have hfinite (s : ℕ) (hs : s ∈ T) : Finite ((ZMod (g * s))ˣ) := by
    letI : NeZero (g * s) := ⟨(Nat.mul_pos hg (hS.trans_le (hTS s hs))).ne'⟩
    infer_instance
  obtain ⟨ρ, hρ⟩ := typeIIShared_finite_maximizers_on T (fun s => (ZMod (g * s))ˣ) hfinite
    (fun s ρ => ‖typeIISharedShortPhysicalError rPhi r ⌊2 * V⌋₊ A B g s
      w₁ L₁ R₁ w₂ L₂ R₂ longScale α (hbRawShortColumn U j a box selection) ρ‖)
  calc
    _ = ∑ s ∈ T, (s.divisors.card : ℝ) ^ J / ((s : ℝ) * L) *
        ‖typeIISharedShortPhysicalError rPhi r ⌊2 * V⌋₊ A B g s
          w₁ L₁ R₁ w₂ L₂ R₂ longScale α (hbRawShortColumn U j a box selection) (ρ s)‖ := by
      apply sum_congr rfl
      intro s hs
      exact congrArg (fun t : ℝ => (s.divisors.card : ℝ) ^ J / ((s : ℝ) * L) * t) (hρ s hs).symm
    _ ≤ _ := hbBoxRight_raw_common_short_phi_bound hk U j a box selection e hmax α hv hVlower hVupper
      hprod hbox H J hH hα A B g L S r rPhi hB hg hL hS T hTS hTH hw₁ hw₂ hscale L₁ R₁ L₂ R₂ ρ

theorem typeIISharedShortPhysicalClassMax_self_bound {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {v V : ℝ}
    (hv : 1000000000000000000000000 ≤ v)
    (hVlower : Real.exp (v / 15) ≤ V) (hVupper : V ≤ Real.exp (v / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (hbox : V ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (e i).val)
    (H J : ℕ) (hH : (H : ℝ) ≤ V * Real.exp (-3 * Real.sqrt v))
    (A B g L S r rPhi : ℕ) (hB : 1 ≤ B) (hg : 0 < g) (hL : 0 < L) (hS : 0 < S)
    (T : Finset ℕ) (hTS : ∀ s ∈ T, S ≤ s) (hTH : ∀ s ∈ T, g * s ≤ H)
    {w₁ w₂ longScale : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hscale : 0 ≤ longScale)
    (L₁ R₁ L₂ R₂ : ℝ) :
    (∑ s ∈ T, (s.divisors.card : ℝ) ^ J / ((s : ℝ) * L) *
      typeIISharedShortPhysicalClassMax rPhi r ⌊2 * V⌋₊ A B g s w₁ L₁ R₁ w₂ L₂ R₂ longScale
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)) ≤
      (5 / ((S : ℝ) * L)) * Real.sqrt
        (108 * (B.divisors.card : ℝ) ^ 2 * V ^ 4 * (2 + v) ^ 65552 *
          (1 + Real.log H) ^ (2 ^ (2 * J + 1)) * Real.exp (-Real.sqrt v / 2)) := by
  apply typeIISharedShortPhysicalClassMax_bound hk U j a box selection e hmax _ hv hVlower hVupper
    hprod hbox H J hH _ A B g L S r rPhi hB hg hL hS T hTS hTH hw₁ hw₂ hscale L₁ R₁ L₂ R₂
  intro n hn
  exact hbRawShortColumn_divisor_envelope hk U j a box selection e hmax (by linarith only [hv])
    hVupper hprod n (mem_Icc.mp hn).1

end
end Erdos287.PairPrimeMoment
