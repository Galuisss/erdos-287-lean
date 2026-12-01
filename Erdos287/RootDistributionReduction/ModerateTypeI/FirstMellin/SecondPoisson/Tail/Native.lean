import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Tail.Trim
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ActiveGeometry.Scales

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

def typeISecondNativeTailError (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    (N D C V₀ : ℝ) (u : ℕ+) (Vs Cs : Finset ℕ+) (Ws : Finset ℤ) : ℂ :=
  typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    D C u Vs Ws Cs (typeISecondNativeB f d R₀ H₀ ξ R H F a b A) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊DITail.height N V₀ C D⌋₊,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C {u} Vs Ws Cs (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w) h

theorem typeISecondNativeTailError_eq_tsum (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    (N D C V₀ : ℝ) (hD : 0 < D) (u : ℕ+) (Vs Cs : Finset ℕ+) (Ws : Finset ℤ) :
    typeISecondNativeTailError f d R₀ H₀ ξ R H F a b A N D C V₀ u Vs Cs Ws =
      ∑' h : {h : ℤ // ⌊DITail.height N V₀ C D⌋₊ < h.natAbs},
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C {u} Vs Ws Cs (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w) h.val := by
  unfold typeISecondNativeTailError
  rw [typeISecondSource_eq_blockCount]
  exact DIPoisson.blockCount_truncation_error _ _ hD _ _ _ _ _ _ _

theorem typeISecondNativeTail_coefficientMass_le (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    (u : ℕ+) (Vs : Finset ℕ+) (Ws : Finset ℤ) (hWs : ∀ w ∈ Ws, w ≠ 0) :
    DITail.coefficientMass {u} Vs Ws (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w) ≤
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b) A) A := by
  classical
  have hh := typeIFirstNativeB_nondiagonal_box_le f d R₀ H₀ ξ R H F a b A
    (Vs.image (fun v : ℕ+ ↦ (v : ℕ))) Ws hWs
  rw [sum_image (fun _ _ _ _ he ↦ PNat.coe_injective he)] at hh
  simpa only [DITail.coefficientMass, sum_singleton] using hh

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeISecondNativeTailError_sq_bound_M26 {N D C U V₀ W₀ : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : 1 ≤ D) (hDn : D ≤ N) (hC : 1 ≤ C) (hCn : C ≤ N)
    (hU : 1 ≤ U) (hUn : U ≤ N) (hV : 1 ≤ V₀) (hVn : V₀ ≤ N)
    (hW : 1 ≤ W₀) (hWn : W₀ ≤ N)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    (u : ℕ+) (hu : (u : ℝ) ≤ 2 * U) (Vs Cs : Finset ℕ+) (Ws : Finset ℤ)
    (hVs : ∀ v ∈ Vs, (v : ℝ) ≤ 2 * V₀)
    (hWcard : (Ws.card : ℝ) ≤ 2 * W₀) (hWs : ∀ w ∈ Ws, w ≠ 0) :
    ‖typeISecondNativeTailError f d R₀ H₀ ξ R H F a b A N D C V₀ u Vs Cs Ws‖ ^ 2 ≤
      N ^ (-180 : ℝ) * typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b) A) A := by
  have hb := typeISecondTail_block_bound_M26 hN hD hDn hC hCn hU hUn hV hVn hW hWn
    {u} Vs Ws Cs (fun v hv ↦ by rcases mem_singleton.mp hv with rfl; exact hu) hVs hWcard
    (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w)
  have hm := typeISecondNativeTail_coefficientMass_le f d R₀ H₀ ξ R H F a b A u Vs Ws hWs
  have hb' : ‖typeISecondNativeTailError f d R₀ H₀ ξ R H F a b A N D C V₀ u Vs Cs Ws‖ ≤
    N ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass {u} Vs Ws
      (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w)) := by
    simpa only [typeISecondNativeTailError, typeISecondSource_eq_blockCount, typeISecondNativeB] using hb
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb' 2
  rw [mul_pow, Real.sq_sqrt (DITail.coefficientMass_nonneg _ _ _ _)] at hh
  have hn : (N ^ (-90 : ℝ)) ^ (2 : ℕ) = N ^ (-180 : ℝ) := by
    rw [← Real.rpow_mul_natCast (pos_of_M26_quarter_le hN).le]
    congr 1
    norm_num
  rw [hn] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _))

theorem typeISecondTail_height_in_main_window_M26 {N V C D : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hV : 0 ≤ V) (hC : 0 ≤ C) (hD : 0 < D) :
    DITail.height N V C D ≤ N ^ (100 * typeISmoothingExponent) * max 1 (2 * V * C / D) := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hm : 10 * N ^ DITail.omega ≤ N ^ (100 * typeISmoothingExponent) := by
    apply le_trans _ (sourceTypeI_active_window_multiplier_M26 hN le_rfl).1
    have hp : N ^ DITail.omega ≤ N ^ (3 * typeISmoothingExponent) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega, typeISmoothingExponent])
    nlinarith only [hp, Real.rpow_nonneg (pos_of_M26_quarter_le hN).le (3 * typeISmoothingExponent)]
  unfold DITail.height
  apply mul_le_mul hm ?_ (by positivity) (by positivity)
  apply max_le_max_left
  rw [show 2 * V * C / D = 2 * (V * C / D) by ring]
  linarith only [div_nonneg (mul_nonneg hV hC) hD.le]

end

end Erdos287.PairPrimeMoment
