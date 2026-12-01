import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.WindowFactory
import Erdos287.ClassicalDI.SharedShort.FirstTail.SharpHeight
import Erdos287.ClassicalDI.Dispersion.GammaFactored.TypeIIData

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment Payment Dispersion.GammaFactored
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def rawFirstHeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N M : ℝ) (auxBlock mainBlock S : ℕ) : ℕ :=
  ⌊typeIISharedFrequencyHeight N M
    ((Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * (2 * S) *
      (2 * (2 : ℝ) ^ auxBlock) ^ 2 * (2 * ((2 : ℝ) ^ mainBlock / S)) ^ 2)⌋₊

def nativeFirstHeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (x ν : ℝ) (auxBlock mainBlock S : ℕ) : ℕ :=
  actualFirstHeight x ((2 : ℝ) ^ auxBlock) ((2 : ℝ) ^ mainBlock / S) S (x / x ^ ν)
    (32 * (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * 2048)

/-- The actual WF region and raw HB physical lengths construct the finite native window inputs. -/
def windowInputs_of_physical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x M ν : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hNx : N ≤ x) (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v))
    (auxBlock mainBlock c V : ℕ) (hV : 0 < V)
    (wf : WFBoxGeometry N x ν auxBlock mainBlock c V)
    (hVlower : Real.exp (Real.log N / 15) ≤ V) (hVupper : (V : ℝ) ≤ Real.exp (Real.log N / 3))
    (hM : 0 < M) (hMratio : x / x ^ ν ≤ 2048 * M) :
    WindowInputs N x auxBlock mainBlock (2 ^ c) V
      (rawFirstHeight A e N M auxBlock mainBlock (2 ^ c))
      (nativeFirstHeight A e x ν auxBlock mainBlock (2 ^ c)) := by
  have hx := hN.trans hNx
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
  have hQ1 : (1 : ℝ) ≤ (2 : ℝ) ^ auxBlock := one_le_pow₀ (by norm_num)
  have hS : (0 : ℝ) < ((2 ^ c : ℕ) : ℝ) := by positivity
  have hR : (0 : ℝ) < (2 : ℝ) ^ mainBlock / (2 ^ c : ℕ) := div_pos (by positivity) hS
  have hMideal : 0 < x / x ^ ν := div_pos hx0 (Real.rpow_pos_of_pos hx0 _)
  have hqr := wfRho_powers hx1 mainBlock c
  have hQ := rpow_dyadicLabelExponent hx1 auxBlock
  have hsEq : ((2 ^ c : ℕ) : ℝ) = wfShortScale c := by simp only [wfShortScale, Nat.cast_pow, Nat.cast_ofNat]
  have hrEq : (2 : ℝ) ^ mainBlock / ((2 ^ c : ℕ) : ℝ) = wfMainScale mainBlock c := by
    simp only [wfMainScale, wfShortScale, Nat.cast_pow, Nat.cast_ofNat]
  have hp := typeII_native_margins wf.region
  have hν1 : ν ≤ 1 := hp.2.2.2.1.le.trans (by norm_num)
  have hMone : 1 ≤ x / x ^ ν := by
    apply (one_le_div (Real.rpow_pos_of_pos hx0 ν)).2
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1.le hν1
  have h2048 : (2048 : ℝ) ≤ x ^ (18 * IntervalMean.v) :=
    ((by norm_num : (2048 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hx))).trans
        (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [IntervalMean.v, DITail.omega]))
  have hb1 := sharp_first_padding_one_le A e (by norm_num : (1 : ℝ) ≤ 2048)
  have hmodel := actualFirstHeight_model hx1.le hQ1 hR.le hS.le hMideal hb1
  have hcoeff := firstHeightCoefficient_sharp_M0 A e hD hN hNx (by norm_num : (1 : ℝ) ≤ 2048) h2048
  have hQcap : (2 : ℝ) ^ auxBlock ≤ x ^ (1 / 10 : ℝ) := by
    rw [← hQ]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (hp.2.1.trans (by norm_num))
  have hRcap : (2 : ℝ) ^ mainBlock / (2 ^ c : ℕ) ≤ x ^ (3 / 5 : ℝ) := by
    rw [hrEq, ← hqr.1]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (hp.2.2.2.2.2.1.le.trans (by norm_num))
  have hScap : ((2 ^ c : ℕ) : ℝ) ≤ x ^ (3 / 5 : ℝ) := by
    rw [hsEq, ← hqr.2]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (hp.2.2.2.2.2.2.2.1.le.trans (by norm_num))
  exact {
    θ := dyadicLabelExponent x auxBlock
    ξ := dyadicLabelExponent x mainBlock
    ν := ν
    ρ := wfRho x mainBlock c
    region := wf.region
    N_le_x := hNx
    x_upper := hxN
    S_pos := Nat.two_pow_pos c
    V_pos := hV
    Q_power := hQ.symm
    R_power := hrEq.trans hqr.1.symm
    S_power := hsEq.trans hqr.2.symm
    short_lower := hVlower
    short_upper := hVupper
    short_separation := by
      simpa only [hsEq, show 2 * (10 : ℝ) ^ 10 = 20000000000 by norm_num] using wf.short_separation
    height_lower := hmodel.1
    height_upper := actualFirstHeight_sharp_le_cube_M0 A e hD hN hNx hQ1 hR.le hS.le hMone
      (by norm_num) h2048 hQcap hRcap hScap
    frequency_cap := firstFrequency_integer_cap_sharp A e hN hNx hQ1 hR.le hS.le hM hMideal (by norm_num) hMratio
    height_model := by
      apply hmodel.2.trans
      have hm0 : 0 ≤ firstHeightModel ((2 : ℝ) ^ auxBlock) ((2 : ℝ) ^ mainBlock / (2 ^ c : ℕ))
          (2 ^ c : ℕ) (x / x ^ ν) := by unfold firstHeightModel; positivity
      have hh := mul_le_mul_of_nonneg_right hcoeff hm0
      have hmodelEq : firstHeightModel ((2 : ℝ) ^ auxBlock) ((2 : ℝ) ^ mainBlock / (2 ^ c : ℕ))
          (2 ^ c : ℕ) (x / x ^ ν) =
          firstHeightModel (x ^ dyadicLabelExponent x auxBlock) (x ^ wfRho x mainBlock c)
            (x ^ (dyadicLabelExponent x mainBlock - wfRho x mainBlock c)) (x / x ^ ν) := by
        rw [hQ, hqr.1, hqr.2, ← hrEq, ← hsEq]
      simpa only [hmodelEq] using hh }

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
