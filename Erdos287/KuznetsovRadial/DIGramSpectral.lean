import Erdos287.KuznetsovRadial.DIWatsonTransform
import Erdos287.KuznetsovRadial.ScaledGramIdentity

/-! The genuine DI multiplier paired with the actual native Fourier coefficient vectors. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution
open scoped Topology ComplexConjugate

variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

lemma nativeKAverage_spectralOrder (p : C(KSpace, ℝ)) {g : ℝ → ℂ} (hg : Continuous g)
    {l U : ℝ} (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U) (r : KSpace) :
    nativeKAverage (spectralOrder (p r)) g = nativeProbeProfile p g r := by
  rw [nativeProbeProfile_apply p hg hl hcut]
  unfold nativeKAverage SpectralProbe.complexProbeAverage
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [K_spectralOrder_real]

lemma nativeKAverage_spectralOrder_conj (r : ℝ) (g : ℝ → ℂ) :
    nativeKAverage (spectralOrder r) (fun s => conj (g s)) =
      conj (nativeKAverage (spectralOrder r) g) := by
  rw [nativeKAverage, nativeKAverage, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [RCLike.conj_smul, map_mul, ← K_spectralOrder_real r (2 * Real.pi * s),
    Complex.conj_ofReal]

/-- The actual K-transform multiplier of the geometric convolution, as a continuous function
on the full real spectrum, including both real and imaginary K orders. -/
def diKTransformProfile (p : C(KSpace, ℝ)) (g h : ℝ → ℂ) : C(KSpace, ℂ) :=
  nativeProbeProfile p g * star (nativeProbeProfile p h)

theorem diKTransformProfile_apply (p : C(KSpace, ℝ)) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) (r : KSpace) :
    diKTransformProfile p g h r = 2 * ∫ x in Ioi (0 : ℝ),
      BesselTransform.K (2 * spectralOrder (p r)) x *
        (diGeometricProfile g h 1 (-1) x / (x : ℂ)) := by
  rw [diGeometricProfile_K_transform _ hg hh hl hk hgcut hhcut,
    nativeKAverage_spectralOrder_conj,
    nativeKAverage_spectralOrder p hg hl hgcut,
    nativeKAverage_spectralOrder p hh hk hhcut]
  change nativeProbeProfile p g r * conj (nativeProbeProfile p h r) = _
  ring

theorem diKTransformProfile_regular_apply (p : C(KSpace, ℝ)) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) {r : KSpace} (hr : 1 / 4 ≤ p r) :
    BesselTransform.oppositeSignTransform (diGeometricProfile g h 1 (-1))
      (Real.sqrt (p r - 1 / 4) : ℂ) =
        (2 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) *
          (Real.sqrt (p r - 1 / 4) : ℂ)) * diKTransformProfile p g h r := by
  have horder : Complex.I * (Real.sqrt (p r - 1 / 4) : ℂ) = spectralOrder (p r) := by
    rw [spectralOrder_of_ge hr]
    ring
  rw [diGeometricProfile_oppositeSignTransform _ hg hh hl hk hgcut hhcut, horder,
    nativeKAverage_spectralOrder_conj,
    nativeKAverage_spectralOrder p hg hl hgcut,
    nativeKAverage_spectralOrder p hh hk hhcut]
  rfl

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complexContinuousCalculus_gram (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f g : C(spectrum ℝ M, ℂ)) (u v : H) :
    inner ℂ (complexContinuousCalculus M hM g u) (complexContinuousCalculus M hM f v) =
      inner ℂ u (complexContinuousCalculus M hM (f * star g) v) := by
  have hre : continuousRealPart (f * star g) =
      continuousRealPart g * continuousRealPart f + continuousImaginaryPart g * continuousImaginaryPart f := by
    ext r
    change (f r * conj (g r)).re = (g r).re * (f r).re + (g r).im * (f r).im
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him : continuousImaginaryPart (f * star g) =
      continuousRealPart g * continuousImaginaryPart f - continuousImaginaryPart g * continuousRealPart f := by
    ext r
    change (f r * conj (g r)).im = (g r).re * (f r).im - (g r).im * (f r).re
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hmove (s : C(spectrum ℝ M, ℝ)) (w : H) :
      inner ℂ (cfcHom (R := ℝ) hM s u) w = inner ℂ u (cfcHom (R := ℝ) hM s w) :=
    (real_cfcHom_isSelfAdjoint M hM s).isSymmetric u w
  simp only [complexContinuousCalculus, hre, him, map_add, map_sub, map_mul,
    add_apply, sub_apply, smul_apply, mul_apply_eq_comp,
    inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I]
  simp_rw [hmove]
  ring_nf
  simp only [Complex.I_sq]
  ring

end Calculus

open MaassPoincare PoincareBound

/-- The full actual opposite-sign trace identity for product-generated DI tests. Its spectral
multiplier is the genuine K transform by `diKTransformProfile_apply` and
`diKTransformProfile_regular_apply`. -/
theorem nativeDI_opposite_product_trace {N : ℕ} (hN : 0 < N) (n m : ℤ)
    (hnpos : 0 < n) (hmneg : m < 0) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h) {l U k V : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hhcut : ∀ s, h s ≠ 0 → k ≤ s ∧ s ≤ V) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hmneg.ne)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diKTransformProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) g h)
        (bandRadialCoefficient hN (j : ℝ) n hnpos.ne'))) atTop
      (𝓝 (∑ q ∈ activeModuliFinset N
          (div_pos hl (show (0 : ℝ) < (n.natAbs : ℝ) by exact_mod_cast Int.natAbs_pos.mpr hnpos.ne'))
          (div_pos hk (show (0 : ℝ) < (m.natAbs : ℝ) by exact_mod_cast Int.natAbs_pos.mpr hmneg.ne)),
        conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
          ((1 / (q.val : ℝ) : ℝ) • diGeometricProfile g h 1 (-1)
            (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val)))) := by
  have hna : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hnpos.ne'
  have hma : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hmneg.ne
  have hs := nativeK_scaled_gram_diGeometric hN n m hnpos.ne' hmneg.ne hg hh hl hk hgcut hhcut
    (div_pos hl hna) (div_pos hk hma)
    (fun _ hy => sqrtProfile_heightSupport hna hgcut hy)
    (fun _ hy => sqrtProfile_heightSupport hma hhcut hy)
  have hnm : n ≠ m := by omega
  simp only [nativeProbeSpectralVector, complexContinuousCalculus_gram,
    Int.sign_eq_one_of_pos hnpos, Int.sign_eq_neg_one_of_neg hmneg, Int.cast_one,
    Int.cast_neg, hnm, ↓reduceIte, zero_add] at hs
  exact hs

end

end Erdos287.KuznetsovRadial
