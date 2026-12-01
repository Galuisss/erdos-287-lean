import Erdos287.ClassicalDI.Dispersion.GammaFactored.WFTransport
import Erdos287.ClassicalDI.Dispersion.GammaFactored.PointTransport
import Erdos287.ClassicalDI.SharedShort.HB.Smoothing

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored
noncomputable section
open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  actualDensityLabels retainedAuxiliaryRoots SieveModel.markedCoefficients retainedLabelCarrier

 theorem productSmooth_eq_actualWFRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ) (σ₀ : ℝ)
    (auxBlock mainBlock block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (X Y B r : ℕ)
    (w : ℝ) (hw : 0 < w)
    (hB : ∀ q ∈ dyadicSlice (largeGammaCarrier N) mainBlock, q ≤ B) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let P := dyadicSlice (largeGammaCarrier N) mainBlock ×ˢ
      dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support) auxBlock
    SharedShort.HB.productSmooth A e N hN1 (f * g) P σ₀ block j box r w X Y =
      SharedShort.actualWFRow A e N hN P f g (Icc 1 B) (Icc 1 Y) (Icc 1 B) (Icc 1 Y)
        (fun u => (hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) u : ℂ))
        (fun u => smoothProductWindowCoefficient r w (hbWindowLower X block) (hbWindowUpper Y block) u
          (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ₀ block j box) v : ℂ))) := by
  classical
  intro hN1 P
  have hAux : P.image Prod.snd ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp (mem_product.mp hp).2).1
  rw [actualWFRow_eq_coprime_points A e N hN P f g B (Icc 1 Y) (Icc 1 Y) _ _ hAux]
  unfold SharedShort.HB.productSmooth SharedShort.HB.point
  have hpoint (m : ℕ) : TypeI.actualUnitPointOnPairs A e N hN1 (f * g) P m =
      unitWFCoprimePoint A e N hN1 f g P B B m :=
    actualUnitPointOnPairs_convolution A e N hN1 f g (dyadicSlice (largeGammaCarrier N) mainBlock)
      (dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support) auxBlock) B m
      (filter_subset _ _) (fun q hq => (largeGammaCarrier_bounds (Threshold.pos_of_quarter_le hN) (mem_filter.mp hq).1).1) hB
  simp_rw [hpoint]
  rw [productPairDomain_eq_rectangle (s := dyadicSlice (Ioc X Y) block) (B := Y)
    (fun m hm => by have := (mem_Ioc.mp (mem_filter.mp hm).1).1; omega)
    (fun m hm => (mem_Ioc.mp (mem_filter.mp hm).1).2), sum_filter, sum_product]
  simp only [smoothProductWindowCoefficient, mul_sum]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  by_cases hp : u * v ∈ dyadicSlice (Ioc X Y) block
  · simp only [hp, ite_true, Nat.cast_mul]
    ring
  · have hcut : typeILongCutoff r w (hbWindowLower X block) (hbWindowUpper Y block) ((u : ℝ) * v) = 0 := by
      by_contra hn
      have hl : (hbWindowLower X block : ℝ) < (u : ℝ) * v :=
        lt_of_not_ge (fun hh => hn (typeILongCutoff_zero_left r hw hh))
      have hr : (u : ℝ) * v < (hbWindowUpper Y block : ℝ) :=
        lt_of_not_ge (fun hh => hn (typeILongCutoff_zero_right r hw hh))
      apply hp
      apply (mem_hbWindow_iff X Y block (u * v)).mpr
      exact_mod_cast (show (hbWindowLower X block : ℝ) < (u : ℝ) * v ∧
        (u : ℝ) * v ≤ hbWindowUpper Y block from ⟨hl, hr.le⟩)
    simp only [hp, ite_false, hcut, Complex.ofReal_zero, mul_zero, zero_mul]

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
