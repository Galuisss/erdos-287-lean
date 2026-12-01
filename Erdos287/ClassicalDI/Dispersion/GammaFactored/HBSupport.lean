import Erdos287.ClassicalDI.Dispersion.GammaGeometry

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem hb_right_support_product_bounds {s : Finset ℕ} {block j v : ℕ} (σ₀ : ℝ)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes s block j)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v ≠ 0) :
    (Erdos287.FactorableUpper.dyadicUpper block : ℝ) / 512 ≤
      (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) * v ∧
      (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) * v ≤
        256 * (Erdos287.FactorableUpper.dyadicUpper block : ℝ) := by
  classical
  let f := fun i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length =>
    (HeathBrown.factors (dyadicHBCutoff block) j)[i.val]
  let T := hbBoxOuterSelection σ₀ block j box
  let M := boxSelectedLower box T
  let V := boxSelectedLower box Tᶜ
  let B := boxSelectedLower box univ
  have hprod : M * V = B := by
    exact prod_mul_prod_compl T (fun i => 2 ^ box i)
  have hlen : (HeathBrown.factors (dyadicHBCutoff block) j).length ≤ 8 := by
    rw [HeathBrown.factors_length _ hj]
    omega
  have hcard : Tᶜ.card ≤ 8 := by
    exact (card_le_univ _).trans (by simpa only [Fintype.card_fin] using hlen)
  have h256 : 2 ^ Tᶜ.card ≤ (256 : ℕ) := (Nat.pow_le_pow_right (by omega) hcard).trans_eq (by norm_num)
  obtain ⟨m, hm, hfull⟩ := (mem_filter.mp hactive).2
  have hm0 : 0 < m := by
    have := (dyadic_selected_product_support univ f box (by exact hfull)).1
    have hp : 0 < B := prod_pos (fun i _ => Nat.two_pow_pos _)
    exact hp.trans_le this
  have hmBounds := dyadicSlice_positive_bounds _ hm hm0
  have hmFull := dyadic_selected_product_support univ f box (by exact hfull)
  have hvBounds := dyadic_selected_product_support Tᶜ f box hv
  have hfull256 : m ≤ B * 256 := by
    apply hmFull.2.trans
    apply Nat.mul_le_mul_left
    simpa only [card_univ, Fintype.card_fin] using (Nat.pow_le_pow_right (by omega : 0 < (2 : ℕ)) hlen)
  have hMvLo : B ≤ M * v := by
    rw [← hprod]
    exact Nat.mul_le_mul_left M hvBounds.1
  have hMvHi : M * v ≤ 256 * B := by
    calc
      _ ≤ M * (V * 256) := Nat.mul_le_mul_left M (hvBounds.2.trans (Nat.mul_le_mul_left V h256))
      _ = _ := by rw [← hprod]; ring
  have hxLo : Erdos287.FactorableUpper.dyadicUpper block ≤ 2 * m := by
    unfold Erdos287.FactorableUpper.dyadicUpper
    rw [pow_succ]
    nlinarith only [hmBounds.1]
  have hxHi : m ≤ Erdos287.FactorableUpper.dyadicUpper block := hmBounds.2.le
  constructor
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 512)).mpr
    exact_mod_cast (by nlinarith only [hxLo, hfull256, hMvLo] :
      Erdos287.FactorableUpper.dyadicUpper block ≤ M * v * 512)
  · exact_mod_cast hMvHi.trans (Nat.mul_le_mul_left 256 (hmFull.1.trans hxHi))

theorem hb_right_dyadic_scale_bounds {s : Finset ℕ} {block j v bv : ℕ} (σ₀ : ℝ)
    (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hactive : box ∈ activeFactorBoxes s block j)
    (hv : hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v ≠ 0)
    (hvb : 2 ^ bv ≤ v ∧ v < 2 ^ (bv + 1)) :
    (Erdos287.FactorableUpper.dyadicUpper block : ℝ) / 1024 ≤
      (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) * (2 : ℝ) ^ bv ∧
      (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) * (2 : ℝ) ^ bv ≤
        256 * (Erdos287.FactorableUpper.dyadicUpper block : ℝ) := by
  have hh := hb_right_support_product_bounds σ₀ hj hj4 box hactive hv
  have hlo : (2 : ℝ) ^ bv ≤ v := by exact_mod_cast hvb.1
  have hhi : (v : ℝ) ≤ 2 * (2 : ℝ) ^ bv := by
    exact_mod_cast (by simpa only [pow_succ, mul_comm] using hvb.2.le)
  have hM : 0 ≤ (boxSelectedLower box (hbBoxOuterSelection σ₀ block j box) : ℝ) := Nat.cast_nonneg _
  constructor
  · have hp := mul_le_mul_of_nonneg_left hhi hM
    linarith only [hh.1, hp]
  · exact (mul_le_mul_of_nonneg_left hlo hM).trans hh.2

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
