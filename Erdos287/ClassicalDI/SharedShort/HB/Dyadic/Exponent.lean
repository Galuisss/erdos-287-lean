import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.FactorData
import Erdos287.ClassicalDI.Dispersion.GammaGeometry

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def shortExponent (x : ℝ) {r : ℕ} (box : Fin r → ℕ) (selection : Finset (Fin r)) : ℝ :=
  ∑ i ∈ selectionᶜ, boxFactorExponent x box i

/-- The WF split exponent is attached to the original selected short-factor product. -/
theorem shortExponent_typeII_bounds_M0 {Prime : Finset ℕ} {block j : ℕ} {theta xi : ℝ}
    (hregion : Block theta xi)
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes Prime block j)
    (hII : ¬hbBoxTypeI (σ theta xi) block j box) :
    1 - 3 * σ theta xi - Payment.dyadicSlack ≤
        shortExponent (Erdos287.FactorableUpper.dyadicUpper block) box (hbBoxOuterSelection (σ theta xi) block j box) ∧
      shortExponent (Erdos287.FactorableUpper.dyadicUpper block) box (hbBoxOuterSelection (σ theta xi) block j box) ≤
        1 / 4 + Payment.dyadicSlack := by
  obtain ⟨m, hm, hactive⟩ := (mem_filter.mp hbox).2
  have hspec := hbBoxSelection_spec (groupable hregion).1.le hj box hm hactive
  have hnot : ¬∃ i, hbBoxSelection (σ theta xi) block j box = {i} ∧ j ≤ i.val ∧
      σ theta xi ≤ boxFactorExponent (Erdos287.FactorableUpper.dyadicUpper block) box i := by
    rintro ⟨i, hi, hij, hwi⟩
    exact hII ⟨i, hij, hwi⟩
  have hb := hspec.resolve_left hnot
  have hinner : (hbBoxOuterSelection (σ theta xi) block j box)ᶜ =
      hbBoxSelection (σ theta xi) block j box := by
    simp only [hbBoxOuterSelection, ite_eq_right hII, compl_compl]
  have herr := Dispersion.hbBoxGroupingError_M0 hx hj hj4 (dyadicHBCutoff block)
  unfold shortExponent
  rw [hinner]
  exact ⟨(sub_le_sub_left herr _).trans hb.1, hb.2.trans (add_le_add le_rfl herr)⟩

theorem short_split_exponent_bounds {theta xi nu : ℝ} (hregion : Block theta xi)
    (hlo : 1 - 3 * σ theta xi - Payment.dyadicSlack ≤ nu)
    (hhi : nu ≤ 1 / 4 + Payment.dyadicSlack) :
    0 ≤ nu - τ ∧ nu - τ ≤ 1 / 3 := by
  rcases hregion with ⟨htheta0, htheta1, hxi0, hxi1⟩
  dsimp [σ, δ, τ, b, Payment.dyadicSlack] at *
  constructor <;> linarith

/-- The original HB short product has its exact exponent and its arity-eight support. -/
theorem shortExponent_support {x : ℝ} (hx : 1 < x) (HU j v : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (hv : hbBoxRight HU j box selection v ≠ 0) :
    x ^ shortExponent x box selection ≤ v ∧
      (v : ℝ) ≤ 256 * x ^ shortExponent x box selection := by
  have hh := boxedConvolution_support_power hx
    (fun i : Fin (HeathBrown.factors HU j).length => (HeathBrown.factors HU j)[i.val])
    box selectionᶜ hv
  have hcard : selectionᶜ.card ≤ 8 := by
    apply (card_le_univ _).trans
    rw [Fintype.card_fin, HeathBrown.factors_length HU hj]
    omega
  have htwo : (2 : ℝ) ^ selectionᶜ.card ≤ 256 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard).trans_eq (by norm_num)
  exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (by linarith only [hx]) _))⟩

theorem shortExponent_dyadic_support {x : ℝ} (hx : 1 < x) (HU j b v : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length))
    (hv : hbBoxRight HU j box selection v ≠ 0) (hvb : v ∈ Ico (2 ^ b) (2 ^ (b + 1))) :
    x ^ shortExponent x box selection ≤ 2 * (2 : ℝ) ^ b ∧
      (2 : ℝ) ^ b ≤ 256 * x ^ shortExponent x box selection := by
  have hh := shortExponent_support hx HU j v hj hj4 box selection hv
  exact ⟨hh.1.trans (by exact_mod_cast
    (by simpa only [pow_succ, mul_comm] using (mem_Ico.mp hvb).2.le)),
    (show (2 : ℝ) ^ b ≤ v by exact_mod_cast (mem_Ico.mp hvb).1).trans hh.2⟩

end
end Erdos287.ClassicalDI.SharedShort.HB
