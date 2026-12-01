import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.FullSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin DoubleHeight
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

def typeISecondNegativeWindowEquiv (P : ℝ) : ↥(frequencyWindow P) ≃ ↥(negativeFrequencyWindow P) :=
  Equiv.ofBijective (fun m ↦ ⟨-(m : ℤ), mem_image.mpr ⟨m.val, m.property, rfl⟩⟩) (by
    constructor
    · intro m n h
      exact Subtype.ext (Int.natCast_inj.mp (neg_injective (congrArg Subtype.val h)))
    · rintro ⟨m, hm⟩
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      exact ⟨⟨n, hn⟩, rfl⟩)

@[simp] theorem typeISecondNegativeWindowEquiv_val (P : ℝ) (m : frequencyWindow P) :
    ((typeISecondNegativeWindowEquiv P m).val : ℤ) = -(m : ℤ) := rfl

def typeISecondNatWindowEquiv (Q : ℝ) : ↥(frequencyWindow Q) ≃ ↥(natCarrier (frequencyWindow Q)) :=
  Equiv.ofBijective (fun n ↦ ⟨(n : ℤ), mem_image.mpr ⟨n.val, n.property, rfl⟩⟩) (by
    constructor
    · intro m n h
      exact Subtype.ext (Int.natCast_inj.mp (congrArg Subtype.val h))
    · rintro ⟨m, hm⟩
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      exact ⟨⟨n, hn⟩, rfl⟩)

@[simp] theorem typeISecondNatWindowEquiv_val (Q : ℝ) (n : frequencyWindow Q) :
    ((typeISecondNatWindowEquiv Q n).val : ℤ) = (n : ℤ) := rfl

theorem typeISecond_mixedPhysicalModuli_neg_m {u v m n : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n) {l : ℝ} (hl : 0 < l) :
    mixedPhysicalModuli (n := (n : ℤ)) (m := -(m : ℤ)) hu hv
        (by exact_mod_cast hn.ne') (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) hl =
      mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) hu hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') hl := by
  ext q
  rw [mem_mixedPhysicalModuli_iff, mem_mixedPhysicalModuli_iff]
  simp only [mixedPhysicalArgument, Int.natAbs_neg]

def typeISecondCOppositeIndexCoefficient {U V P Q Y : ℝ} (D : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (p : TypeISecondCIndex U V P Q Y hY) : ℂ :=
  B p.1 p.2.2.1 * ((D / ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val) : ℝ) : ℂ) *
    mixedKloostermanSum p.2.2.2.val (p.2.2.1 : ℤ) (-(p.2.1 : ℤ))

def typeISecondCOppositeRawSource {U V : ℝ} (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ p : TypeISecondCIndex U V P Q Y hY, typeISecondCOppositeIndexCoefficient D hY B p *
    (DICutoff.schwartzPhi DICutoff.order ((p.2.2.2.val.val : ℝ) / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        (((unitRegularSign negative : ℤ) : ℝ) * D * p.2.1 /
          ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val)))

set_option maxHeartbeats 800000 in
theorem typeISecondCOppositeIntegrand_eq_sum {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :
    typeISecondCOppositeIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ =
      ∑ p : TypeISecondCIndex U V P Q Y hY,
        typeISecondCOppositeIndexCoefficient D hY B p * typeISecondCIndexPoint C D hY negative p ξ := by
  classical
  simp only [typeISecondCOppositeIntegrand, Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  unfold subfamilyOppositeRawGeometry mixedOppositeRawGeometry
  simp only [mul_sum]
  rw [← Equiv.sum_comp (typeISecondNegativeWindowEquiv P)]
  apply sum_congr rfl
  intro m hm
  rw [← Equiv.sum_comp (typeISecondNatWindowEquiv Q)]
  apply sum_congr rfl
  intro n hn
  simp only [typeISecondNegativeWindowEquiv_val, typeISecondNatWindowEquiv_val,
    typeISecondCHColumnInt, Int.natAbs_neg, Int.natAbs_natCast, natCoefficient, Int.toNat_natCast,
    typeISecondCBColumn, starRingEnd_apply, star_star]
  unfold mixedPhysicalGeometricSum
  rw [typeISecond_mixedPhysicalModuli_neg_m _ _ (frequencyWindow_pos m.property) (frequencyWindow_pos n.property)]
  simp only [mul_sum]
  symm
  apply typeISecond_sum_subtype_eq
  intro x
  simp only [typeISecondCOppositeIndexCoefficient, typeISecondCIndexPoint, typeISecondCIndexArgument,
    typeISecondPhysicalArgument_nat, star_mixedKloostermanSum, Complex.real_smul,
    mixedPhysicalArgument, Int.natAbs_neg, Int.natAbs_natCast, mixedRealModulus, Nat.cast_mul]
  rw [typeISecond_mixedKloosterman_comm x.val (-(m : ℤ)) (n : ℤ)]
  have hu : Real.sqrt (q.val.val.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast coprimePair_left_pos q)).ne'
  have huc : ((Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu
  push_cast
  field_simp [hu, huc] <;> ring

set_option maxHeartbeats 600000 in
theorem typeISecondCOppositeRawSource_eq_integral {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCOppositeRawSource D C P Q Y hY negative B =
      ∫ ξ : ℂ, typeISecondCOppositeIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ := by
  classical
  unfold typeISecondCOppositeRawSource
  simp_rw [typeISecondCIndexPoint_inverse hU hV hD hC hP hQ hY hscale negative, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun p _ ↦ (typeISecondCIndexPoint_integrable C D hY negative p).const_mul _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ (typeISecondCOppositeIntegrand_eq_sum hU hV D C P Q Y hY negative B ξ).symm

def typeISecondCOppositeFullSource {U V : ℝ} (D C P Q : ℝ) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli q.val.val.1 q.val.val.2 C,
      (B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
        mixedKloostermanSum c (n : ℤ) (-(m : ℤ))) *
          typeISecondCPrimitiveKernel D C ((unitRegularSign negative : ℤ) : ℝ) m c

set_option maxHeartbeats 600000 in
theorem typeISecondCOppositeFullSource_eq_raw {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCOppositeFullSource D C P Q negative B =
      typeISecondCOppositeRawSource D C P Q Y hY negative B := by
  classical
  unfold typeISecondCOppositeFullSource typeISecondCOppositeRawSource
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  have hqUV := dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV.le q.val
  have hh := typeISecondCPrimitive_complete (D := D) (ε := ((unitRegularSign negative : ℤ) : ℝ))
    (coprimePair_left_pos q) (coprimePair_right_pos q)
    (frequencyWindow_pos m.property) (frequencyWindow_pos n.property) (zero_lt_one.trans hU) hV hC hP hQ
    hY hqUV.1 hqUV.2 (frequencyWindow_bounds hP.le m.property) (frequencyWindow_bounds hQ.le n.property)
    hscale (fun c ↦ B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
      mixedKloostermanSum c (n : ℤ) (-(m : ℤ)))
  apply hh.trans
  symm
  apply typeISecond_sum_subtype_eq
  intro c
  rfl

attribute [local irreducible] sieveDimension M26 DICutoff.order

set_option maxHeartbeats 600000 in
theorem typeISecondCOppositeFullSource_averaged_bound_M26 {N U V D C P Q Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C) (hP : 1 ≤ P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (hlevel : 4 * (U * V) ≤ N ^ (3 : ℕ))
    (hgapI : ∀ (L : ℕ+) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s (negativeFrequencyWindow P)
        (fun _ hn ↦ ne_of_lt (negativeFrequencyWindow_neg hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q))
        (fun _ hn ↦ ne_of_gt (natCarrier_positive _ (fun _ hm ↦ frequencyWindow_pos hm) _ hn)))
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (u : ℕ) (negativeB negativeFourier : Bool) :
    ‖typeISecondCOppositeFullSource D C P Q negativeFourier
      (typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negativeB)‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D
        (naturalSourceGain 0 (2 * V * C / D) P)
        (typeIFirstCoefficientEnergy f d R₀ H₀ ξ
          (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
            typeIFirstRowCarrier R H F α β) A) A)
        (Real.sqrt (N ^ (1 / (10 : ℝ) ^ 18)) * averagedLevelGain (U * V) V (C / (2 * Real.pi))) := by
  let B := typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negativeB
  have hP₀ : 0 < 2 * V * C / D := by positivity
  have hscale' : Y = (C / (2 * Real.pi)) * V * Real.sqrt U / Real.sqrt (P * Q) := by
    rw [hscale]
    field_simp <;> ring
  have hF : 1 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by positivity)
  have hb := typeISecondCOpposite_mellin_bound (C := C) hU hV hD.le hP hQ hP₀ hY negativeFourier B hPL hscale'
    hgapI hgapJ hF (fun l _ hl ↦ typeISecondDI_divisor_le_M26 hN hlevel l hl)
  rw [typeISecondCOppositeFullSource_eq_raw hU (zero_lt_one.trans_le hV) hC
    (zero_lt_one.trans_le hP) hQ hY hscale,
    typeISecondCOppositeRawSource_eq_integral hU (zero_lt_one.trans_le hV) hD hC
      (zero_lt_one.trans_le hP) hQ hY hscale]
  apply hb.2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply typeISecondDI_blockCoefficient_mono hU hV (typeISecondCSource_window_one hY) hD.le
    (naturalSourceGain_nonneg _ _ _) (mul_nonneg (Real.sqrt_nonneg _) (averagedLevelGain_nonneg _ _ _))
  exact typeISecondDICoefficient_energy_le f d R₀ H₀ ξ R H F α β A u negativeB Q

end

end Erdos287.PairPrimeMoment
