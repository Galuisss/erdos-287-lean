import Erdos287.ClassicalDI.SharedShort.RetainedData
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Deletion
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Retained
import Erdos287.ClassicalDI.SharedShort.HB.Assembly.SourceGeometry

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
set_option maxHeartbeats 800000

/-- The literal retained source budget pays the complete original HB row. -/
theorem actualWFRow_typeII_of_retained_budget_M0 {n : ℕ} {A : IntegerTemplate sieveDimension}
    {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x : ℝ}
    {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N}
    {auxBlock mainBlock longBlock shortHBBlock shortWFBlock HU Hj : ℕ}
    {box : Fin (HeathBrown.factors HU Hj).length → ℕ}
    {selection : Finset (Fin (HeathBrown.factors HU Hj).length)}
    {Aux WF : Finset ℕ} {f : ArithmeticFunction ℂ} {Yphysical : ℕ} {L R theta xi nu rho : ℝ}
    (g : RetainedSourceData A e N x hN auxBlock mainBlock longBlock shortHBBlock shortWFBlock
      HU Hj box selection Aux WF f Yphysical L R theta xi nu rho)
    (hretained : g.budget)
    (gshort : ArithmeticFunction ℂ)
    (hgshort : ∀ s, ‖gshort s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAuxP : Aux = (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock).image Prod.snd)
    (hj : 1 ≤ Hj) (hj4 : Hj ≤ 4) (B : ℕ) (hB : 0 < B)
    (hfactor : box ∈ factorBoxVectors (HeathBrown.factors HU Hj).length B)
    (hBN : ((2 * B : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hxMarked : x ≤ 100 * A.modulus * N) :
    ‖actualWFRow A e N hN (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) f gshort
      (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1))) (dyadicSlice (Icc 1 Yphysical) longBlock) WF
      (Icc 1 ⌊2 * (2 : ℝ) ^ shortHBBlock⌋₊) (fun u => (hbBoxLeft HU Hj box selection u : ℂ))
      (fun u => smoothProductWindowCoefficient DICutoff.order (typeILongWidth N Yphysical) L R u
        (hbRawShortColumn HU Hj shortHBBlock box selection))‖ ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hJ : 10 ^ 18 + 6 ≤ sieveDimension :=
    ((by norm_num [PairPrimeMoment.rootControlExponent] : 10 ^ 18 + 6 ≤ 2 * PairPrimeMoment.rootControlExponent).trans
      PairPrimeMoment.rootControlExponent_bound).trans Threshold.dimension_ge_legacy
  have hp3 (r : ℝ) (hr : r ≤ 3) : N ^ r ≤ N ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hr
  have hAux (a : ℕ) (ha : a ∈ Aux) : a ≤ 2 ^ (auxBlock + 1) := by
    have had := g.aux_support ha
    have hap := (Dispersion.retainedLabelCarrier_actual_bounds e
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) (mem_filter.mp had).1).1
    exact (dyadicSlice_positive_bounds _ had hap).2.le
  have hWF (r : ℕ) (hr : r ∈ WF) : r ≤ ⌊N ^ (27 / 50 : ℝ)⌋₊ := by
    have hm := g.wf_support hr
    change r ∈ Icc 1 ⌊N ^ (27 / 50 : ℝ)⌋₊ at hm
    exact (mem_Icc.mp hm).2
  have hWFactual (r : ℕ) (hr : r ∈ WF) : 0 < r ∧ (r : ℝ) ≤ N := by
    have hm := g.wf_support hr
    change r ∈ Icc 1 ⌊N ^ (27 / 50 : ℝ)⌋₊ at hm
    refine ⟨(mem_Icc.mp hm).1, ?_⟩
    apply (show (r : ℝ) ≤ N ^ (27 / 50 : ℝ) from
      (by exact_mod_cast (mem_Icc.mp hm).2 : (r : ℝ) ≤ ⌊N ^ (27 / 50 : ℝ)⌋₊).trans
        (Nat.floor_le (Real.rpow_nonneg hN0.le _))).trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (27 / 50 : ℝ) ≤ 1)
  have hSN : ((2 * 2 ^ shortWFBlock : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      g.first_short_N.trans (hp3 (1 / 2) (by norm_num))
  have hAN : ((2 ^ (auxBlock + 1) : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm] using
      g.first_aux_N.trans (hp3 (1 / 10) (by norm_num))
  have hRN : (⌊N ^ (27 / 50 : ℝ)⌋₊ : ℝ) ≤ N ^ (3 : ℕ) :=
    (Nat.floor_le (Real.rpow_nonneg hN0.le _)).trans (hp3 _ (by norm_num))
  have hC : Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1)) ⊆ Ico (2 ^ shortWFBlock) (2 * 2 ^ shortWFBlock) := by
    intro s hs
    have hh := mem_Ico.mp hs
    exact mem_Ico.mpr ⟨hh.1, by simpa only [pow_succ, mul_comm] using hh.2⟩
  have hU (u : ℕ) (hu : u ∈ dyadicSlice (Icc 1 Yphysical) longBlock) :
      (2 : ℝ) ^ longBlock ≤ u ∧ (u : ℝ) ≤ 4 * (2 : ℝ) ^ longBlock := by
    have hh := dyadic_long_support Yphysical longBlock u hu
    exact ⟨hh.1, hh.2.trans (by nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 2) longBlock])⟩
  have hSV : ((2 ^ shortWFBlock : ℕ) : ℝ) ≤ (2 : ℝ) ^ shortHBBlock * N ^ (-(1 / 20000000000 : ℝ)) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using short_separation_from_ideal hN g.context.N_le_x (by positivity)
      g.ideal.region g.ideal.short_power g.ideal.ideal_short_upper
  have hret := hretained
  unfold RetainedSourceData.budget at hret
  have hdelete := actualRootFamily_hb_inner_delete_M0 g
  have hTT := actualRootFamily_bound_from_retained A e hN Aux WF
    (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1))) (2 ^ shortWFBlock)
    (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) (fun s => coprimeWFFactor f s)
    HU Hj shortHBBlock box selection DICutoff.order DICutoff.order
    (show 0 < (2 : ℝ) ^ longBlock by positivity) (typeILongWidth N Yphysical) L R
    (by simpa only [RetainedSourceData.source, Nat.cast_pow, Nat.cast_ofNat] using hret)
    (by simpa only [RetainedSourceData.source, Nat.cast_pow, Nat.cast_ofNat] using hdelete)
  exact actualWFRow_window_subexp_of_root_family_M0 A e g.context.template_bound
    (N := N) (V := (2 : ℝ) ^ shortHBBlock) (M := (2 : ℝ) ^ longBlock) hN
    (Native.actualSharedPairCarrier A e N hN auxBlock mainBlock) f gshort (10 ^ 18 + 6) hJ g.f_norm hgshort
    Aux WF (Ico (2 ^ shortWFBlock) (2 ^ (shortWFBlock + 1))) (2 ^ shortWFBlock)
    (2 ^ (auxBlock + 1)) ⌊N ^ (27 / 50 : ℝ)⌋₊ (Nat.two_pow_pos _) hC hAux hWF hSN hAN hRN hSV
    HU Hj shortHBBlock B box selection g.lengths.arity g.lengths.factors g.lengths.maximal
    g.lengths.short_lower g.lengths.short_upper g.lengths.factor_lower g.lengths.factor_upper g.lengths.short_N
    hB hj hj4 hfactor (dyadicSlice (Icc 1 Yphysical) longBlock) hU (by positivity)
    g.lengths.long_N hBN DICutoff.order (typeILongWidth_pos hN0 g.physical_pos) L R hAuxP
    ⌈5 * (2 : ℝ) ^ longBlock⌉₊ (Nat.le_ceil _) x g.context.N_le_x hxMarked
    g.lengths.product_upper g.lengths.long_one (Yphysical : ℝ) (by exact_mod_cast g.physical_pos)
    g.lengths.mixed_product g.lengths.long_lower (by norm_num)
    (fun a ha => (mem_filter.mp (g.aux_support ha)).1) hWFactual g.main_N rfl rfl hTT

end
end Erdos287.ClassicalDI.SharedShort.HB
