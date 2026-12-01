import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.NewGeometry
import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Active

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Original HB factors and their actual physical dyadic lengths. -/
structure CellLengths (N x : ℝ) (Y HU j a b : ℕ)
    (box : Fin (HeathBrown.factors HU j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors HU j).length)) where
  k : ℕ
  arity : k ≤ 7
  factors : Fin (k + 1) ≃ ↥(selectionᶜ)
  maximal : ∀ i, box (factors i).val ≤ box (factors 0).val
  factor_lower : (∏ i, (2 : ℝ) ^ box (factors i).val) ≤ 2 * (2 : ℝ) ^ b
  factor_upper : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (k + 1) * ∏ i, (2 : ℝ) ^ box (factors i).val
  short_ideal_lower : x ^ shortExponent x box selection ≤ 2 * (2 : ℝ) ^ b
  short_ideal_upper : (2 : ℝ) ^ b ≤ 256 * x ^ shortExponent x box selection
  short_lower : Real.exp (Real.log N / 15) ≤ (2 : ℝ) ^ b
  short_upper : (2 : ℝ) ^ b ≤ Real.exp (Real.log N / 3)
  short_power_lower : N ^ (3 / 40 : ℝ) ≤ (2 : ℝ) ^ b
  short_power_upper : (2 : ℝ) ^ b ≤ N ^ (3 / 10 : ℝ)
  short_N : 2 * (2 : ℝ) ^ b ≤ N ^ (3 : ℕ)
  long_one : 1 ≤ (2 : ℝ) ^ a
  long_lower : N ^ (2 / 3 : ℝ) / 10 ≤ (2 : ℝ) ^ a
  long_N : 4 * (2 : ℝ) ^ a ≤ N ^ (3 : ℕ)
  product_upper : (2 : ℝ) ^ a * (2 : ℝ) ^ b ≤ x
  product_lower : x ≤ 8 * (2 : ℝ) ^ a * (2 : ℝ) ^ b
  mixed_product : 4 * (2 : ℝ) ^ a * (2 : ℝ) ^ b ≤ 10 * Y

theorem CellLengths.long_ideal_bounds {N x : ℝ} {Y HU j a b : ℕ}
    {box : Fin (HeathBrown.factors HU j).length → ℕ}
    {selection : Finset (Fin (HeathBrown.factors HU j).length)}
    (g : CellLengths N x Y HU j a b box selection) :
    (2 : ℝ) ^ a ≤ 2 * (x / x ^ shortExponent x box selection) ∧
      x / x ^ shortExponent x box selection ≤ 2048 * (2 : ℝ) ^ a := by
  have hx0 : 0 < x := (show 0 < (2 : ℝ) ^ a * (2 : ℝ) ^ b by positivity).trans_le g.product_upper
  exact raw_ideal_long_scales (by positivity) (Real.rpow_pos_of_pos hx0 _) g.product_upper
    g.product_lower g.short_ideal_lower g.short_ideal_upper

theorem nonempty_cellLengths_of_nonzero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (C T : Finset ℕ) (X Y block j a b : ℕ)
    (hX : N ≤ X) (hNx : N ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ))
    (hxN : (Erdos287.FactorableUpper.dyadicUpper block : ℝ) ≤ N ^ (1 + 2 * IntervalMean.v))
    {theta xi : ℝ} (hregion : Block theta xi) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hbox : box ∈ activeFactorBoxes (Ioc X Y) block j)
    (hII : ¬hbBoxTypeI (σ theta xi) block j box)
    (r : ℕ) {w : ℝ} (hw : 0 < w)
    (hrow : actualWFRow A e N hN P f g C (dyadicSlice (Icc 1 Y) a) T
      (Icc 1 ⌊2 * (2 : ℝ) ^ b⌋₊)
      (fun u => (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection (σ theta xi) block j box) u : ℂ))
      (fun u => smoothProductWindowCoefficient r w (hbWindowLower X block) (hbWindowUpper Y block) u
        (hbRawShortColumn (dyadicHBCutoff block) j b box (hbBoxOuterSelection (σ theta xi) block j box))) ≠ 0) :
    Nonempty (CellLengths N (Erdos287.FactorableUpper.dyadicUpper block) Y (dyadicHBCutoff block) j a b box
      (hbBoxOuterSelection (σ theta xi) block j box)) := by
  obtain ⟨s, hs, u, hu, v, hv, hsf, halpha, hbeta, hprod⟩ := actualWFRow_hb_window_nonzero
    A e N hN P f g C T X Y (dyadicHBCutoff block) j a b block box _ r hw hrow
  have hinner := hb_typeII_actual_inner_power_bounds_M0 hN hNx hxN hregion hj hj4 box hbox hII hbeta hv
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hideal := shortExponent_dyadic_support (hN1.trans_le hNx) (dyadicHBCutoff block) j b v hj hj4 box _ hbeta hv
  have hVv : (2 : ℝ) ^ b ≤ v := by exact_mod_cast (mem_Ico.mp hv).1
  have hV1 : 1 < (2 : ℝ) ^ b := (Real.one_lt_rpow hN1 (by norm_num : (0 : ℝ) < 3 / 40)).trans_le hinner.1
  have hv1 : v ≠ 1 := by
    intro he
    have hh := hV1.trans_le hVv
    simpa only [he, Nat.cast_one, lt_self_iff_false] using hh
  obtain ⟨k, hk, eHB, hmax, hfactorlo, hfactorhi⟩ := exists_hb_short_factor_data
    (dyadicHBCutoff block) j b v hj hj4 box _ hbeta hv1 hv
  have hexp := hb_short_exp_scales hN hinner.1 hinner.2 hv
  have hMu := dyadic_long_support Y a u hu
  have hprodlo : N ≤ (u : ℝ) * v := hX.trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hprod).1).1.le)
  have hprodhi : (u : ℝ) * v ≤ Y := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hprod).1).2
  have hmixed := hb_long_mixed_geometry hN1.le (by positivity) (by positivity)
    (Nat.cast_nonneg u) (Nat.cast_nonneg v) hMu.1 hMu.2 hVv hinner.2 hprodlo hprodhi
  have hscale := actualWFRow_hb_window_scale A e N hN P f g C T X Y (dyadicHBCutoff block) j a b block box _ r hw hrow
  have hscale' := actualWFRow_hb_window_scale_lower A e N hN P f g C T X Y (dyadicHBCutoff block) j a b block box _ r hw hrow
  have h100 := Dispersion.hundred_le_omega_power hN
  have hsmall (z : ℝ) (hz : z ≤ 100) : z ≤ N ^ IntervalMean.v := by simpa only [IntervalMean.v] using hz.trans h100
  have hVupper : (2 : ℝ) ^ b ≤ N ^ (3 / 10 : ℝ) := hVv.trans hinner.2
  have hVN : 2 * (2 : ℝ) ^ b ≤ N ^ (3 : ℕ) := by
    apply (mul_le_mul (hsmall 2 (by norm_num)) hVupper (by positivity) (by positivity)).trans
    rw [← Real.rpow_add hN0, ← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [IntervalMean.v])
  have hMupper : (2 : ℝ) ^ a ≤ (Erdos287.FactorableUpper.dyadicUpper block : ℝ) :=
    (le_mul_of_one_le_right (by positivity : 0 ≤ (2 : ℝ) ^ a) hV1.le).trans hscale.1
  have hMN : 4 * (2 : ℝ) ^ a ≤ N ^ (3 : ℕ) := by
    apply (mul_le_mul (hsmall 4 (by norm_num)) (hMupper.trans hxN) (by positivity) (by positivity)).trans
    rw [← Real.rpow_add hN0, ← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [IntervalMean.v])
  exact ⟨{
    k := k, arity := hk, factors := eHB, maximal := hmax, factor_lower := hfactorlo, factor_upper := hfactorhi
    short_ideal_lower := hideal.1, short_ideal_upper := hideal.2
    short_lower := hexp.1, short_upper := hexp.2, short_power_lower := hinner.1, short_power_upper := hVupper
    short_N := hVN, long_one := one_le_pow₀ (by norm_num)
    long_lower := hmixed.1, long_N := hMN, product_upper := hscale.1, product_lower := hscale'
    mixed_product := hmixed.2.2 }⟩

end
end Erdos287.ClassicalDI.SharedShort.HB
