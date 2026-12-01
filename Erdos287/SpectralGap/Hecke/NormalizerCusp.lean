module

public import Erdos287.SpectralGap.Hecke.FrickeSymmetry
public import Erdos287.SpectralGap.Hecke.CuspAction
public import Erdos287.MaassPoincare.CuspTransport.Smooth

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def normalizerSmoothPullback {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hL : a * b = L)
    (F : smoothL2Domain L) : smoothL2Domain L := by
  subst L
  exact CuspTransport.smoothPullback w ha F

lemma normalizerSmoothPullback_val {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hL : a * b = L)
    (F : smoothL2Domain L) (z : UpperHalfPlane) :
    (normalizerSmoothPullback w ha hL F).val z = F.val (w.element ha • z) := by
  subst L
  rfl

lemma normalizerSmoothPullback_embedding {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hL : a * b = L)
    (F : smoothL2Domain L) :
    smoothL2Embedding L (normalizerSmoothPullback w ha hL F) =
      normalizerUnitary w ha hL (smoothL2Embedding L F) := by
  subst L
  exact CuspTransport.smoothL2Embedding_smoothPullback w ha F

/-- Actual integral normalisers transport classical vanishing of every genuine cusp
constant term. The proof uses their concrete rational affine cusp changes. -/
theorem normalizerSmoothPullback_allCuspidal {a b L : ℕ} (w : Data a b) (ha : 0 < a)
    (hL : a * b = L) (hLp : 0 < L) (F : smoothL2Domain L) (hc : IsAllCuspidal hLp F) :
    IsAllCuspidal hLp (normalizerSmoothPullback w ha hL F) := by
  intro γ y hy
  let G := normalizerSmoothPullback w ha hL F
  let row : ℝ → ℂ := fun x => modularCuspChart hLp G γ (horocyclePoint x y hy)
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  have hrow : Continuous row := by
    simpa only [hcoord] using ((modularCuspChart_coordinateSmooth hLp G γ).horizontal y hy).continuous
  have hper : Function.Periodic row 1 := by
    intro x
    have hh := modularCuspChart_periodic hLp G γ 1 (horocyclePoint x y hy)
    have he : (1 : ℝ) +ᵥ horocyclePoint x y hy = horocyclePoint (x + 1) y hy := by
      simpa only [Int.cast_one] using (horocyclePoint_add_int 1 x y hy).symm
    simpa only [Int.cast_one, he] using hh
  obtain ⟨δ, U, hfac⟩ := integralSL_mul_upper_factor ha w.integralMatrix w.det_integralMatrix γ
  change w.element ha * realEmbedding γ = realEmbedding δ * U.element ha at hfac
  have hs : (0 : ℝ) < U.affineScale := by exact_mod_cast U.affineScale_pos
  have hk : (U.affineScale : ℝ) * (a : ℝ) = ((U.a ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast U.affineScale_mul_level
  have he (x : ℝ) : row x = modularCuspChart hLp F δ (horocyclePoint
      ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / L)
      ((U.affineScale : ℝ) * y) (mul_pos hs hy)) := by
    change (normalizerSmoothPullback w ha hL F).val
      (γ • (widthDilation hLp • horocyclePoint x y hy)) = _
    rw [normalizerSmoothPullback_val, ← realEmbedding_smul γ, ← mul_smul, hfac,
      mul_smul, realEmbedding_smul, upperIntegral_normalized_row hLp ha U]
    rfl
  have hlong : (∫ x in (0 : ℝ)..(a : ℝ), row x) = 0 := by
    simp_rw [he]
    exact allCuspidal_affine_row_integral_eq_zero hLp F hc δ hy hs
      ((U.affineShift : ℝ) / L) (a : ℝ) (U.a ^ 2) hk
  have hz := periodic_integral_eq_zero_of_nat_multiple hrow hper ha hlong
  simpa only [heightFourierCoefficient, phase, neg_zero, Int.cast_zero, zero_mul,
    Complex.exp_zero, mul_one, hcoord] using hz

def smoothFricke {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) : smoothL2Domain N :=
  normalizerSmoothPullback (frickeData N) hN (Nat.mul_one N) F

theorem smoothFricke_embedding {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) :
    smoothL2Embedding N (smoothFricke hN F) = frickeUnitary hN (smoothL2Embedding N F) :=
  normalizerSmoothPullback_embedding (frickeData N) hN (Nat.mul_one N) F

theorem smoothFricke_allCuspidal {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hc : IsAllCuspidal hN F) : IsAllCuspidal hN (smoothFricke hN F) :=
  normalizerSmoothPullback_allCuspidal (frickeData N) hN (Nat.mul_one N) hN F hc

end

end Erdos287.SpectralGap.Hecke
