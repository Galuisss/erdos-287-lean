import Erdos287.SpectralGap.Residual.HeckeAction
import Erdos287.TauCetiPort.Hecke.FourierSmooth

namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare Hecke
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma mean_eq_integral (F : UpperHalfPlane → ℂ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F 0 y = ∫ x in (0 : ℝ)..1, F (horocyclePoint x y hy) := by
  unfold heightFourierCoefficient
  simp only [phase, neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  rfl

/-- The normalized infinity chart has the original infinity constant term at height `N*y`. -/
lemma normalized_infinity_mean {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (modularCuspChart hN F 1) 0 y =
      heightFourierCoefficient F.val 0 ((N : ℝ) * y) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mean_eq_integral _ hy, mean_eq_integral _ (mul_pos hNpos hy)]
  have he (x : ℝ) : modularCuspChart hN F 1 (horocyclePoint x y hy) =
      F.val (horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos hNpos hy)) := by
    simp only [modularCuspChart, one_smul, TauCetiPort.Hecke.dilation_horocyclePoint]
  simp_rw [he]
  have hper := TauCetiPort.Hecke.horocycleRow_periodic F.val
    (fun z => by simpa only [Int.cast_one] using smooth_horizontal_periodic F 1 z)
    (mul_pos hNpos hy)
  have hcont := F.property.2.1.continuous.comp (horocyclePoint_continuous (mul_pos hNpos hy))
  have hh := periodic_integral_affine hcont hper hNpos.ne' 0 1 N (by simp)
  simpa only [Function.comp_def, add_zero, Complex.ofReal_one, one_mul] using hh

/-- The original infinity constant term, in its original unscaled height coordinate. -/
theorem infinityMean_eq_power {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F.val 0 y = heightFourierCoefficient F.val 0 1 *
      ZeroMode.power (1 / 2 - r) y := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hn : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcy := cuspMean_eq_power hN F 1 hr hF (div_pos hy hNpos)
  have hc1 := cuspMean_eq_power hN F 1 hr hF (div_pos zero_lt_one hNpos)
  rw [normalized_infinity_mean hN F (div_pos hy hNpos), mul_div_cancel₀ y hn] at hcy
  rw [normalized_infinity_mean hN F (div_pos zero_lt_one hNpos), mul_one_div_cancel hn] at hc1
  rw [hcy, hc1]
  have he : ZeroMode.power (1 / 2 - r) (y / (N : ℝ)) =
      ZeroMode.power (1 / 2 - r) (1 / (N : ℝ)) * ZeroMode.power (1 / 2 - r) y := by
    unfold ZeroMode.power
    rw [← Complex.ofReal_mul, ← Real.mul_rpow (by positivity : 0 ≤ 1 / (N : ℝ)) hy.le]
    congr 2
    ring
  rw [he, mul_assoc]

/-- The scalar forced by a nonzero original infinity mean. -/
def infinityHeckeValue (p : ℕ) (r : ℝ) : ℂ :=
  ((p : ℝ) ^ r + (p : ℝ) ^ (-r) : ℝ)

lemma infinityHeckeValue_eq (p : ℕ) (hp : 0 < p) (r : ℝ) :
    infinityHeckeValue p r = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
      (ZeroMode.power (1 / 2 - r) p + (p : ℂ) * ZeroMode.power (1 / 2 - r) (1 / p)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpR).ne'
  have hfirst : (p : ℝ) ^ (1 / 2 - r) = Real.sqrt (p : ℝ) * (p : ℝ) ^ (-r) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpR]
    congr 1 <;> ring
  have hsecond : (p : ℝ) * (1 / (p : ℝ)) ^ (1 / 2 - r) =
      Real.sqrt (p : ℝ) * (p : ℝ) ^ r := by
    rw [one_div, Real.inv_rpow hpR.le, ← Real.rpow_neg hpR.le, Real.sqrt_eq_rpow]
    calc
      _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(1 / 2 - r)) := by rw [Real.rpow_one]
      _ = (p : ℝ) ^ (1 / 2 + r) := by rw [← Real.rpow_add hpR]; congr 1; ring
      _ = _ := Real.rpow_add hpR _ _
  have he : ((p : ℝ) ^ r + (p : ℝ) ^ (-r)) = (Real.sqrt (p : ℝ))⁻¹ *
      ((p : ℝ) ^ (1 / 2 - r) + (p : ℝ) * (1 / (p : ℝ)) ^ (1 / 2 - r)) := by
    rw [hfirst, hsecond]
    field_simp
    ring
  simpa only [infinityHeckeValue, ZeroMode.power, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using
      congrArg Complex.ofReal he

/-- A native good-prime eigenfunction with nonzero infinity mean has the actual unramified
Eisenstein eigenvalue `p^r + p^(-r)`. -/
theorem heckeEigenvalue_of_infinityMean_ne_zero {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z)
    (χ : ℂ) (hT : smoothHeckeCorrespondence hN hp.pos F = χ • F)
    (hc : heightFourierCoefficient F.val 0 1 ≠ 0) : χ = infinityHeckeValue p r := by
  have he := TauCetiPort.Hecke.smoothHecke_heightFourierCoefficient hN hp hpN F 0 zero_lt_one
  rw [hT] at he
  change heightFourierCoefficient (fun z => χ * F.val z) 0 1 = _ at he
  rw [TauCetiPort.Smooth.heightFourierCoefficient_const_mul] at he
  simp only [dvd_zero, ite_true, Int.zero_ediv, Int.mul_zero, mul_one] at he
  rw [infinityMean_eq_power hN F hr hF (y := p) (by exact_mod_cast hp.pos),
    infinityMean_eq_power hN F hr hF (y := 1 / p)
      (one_div_pos.mpr (by exact_mod_cast hp.pos))] at he
  rw [infinityHeckeValue_eq p hp.pos r]
  apply mul_right_cancel₀ hc
  calc
    χ * heightFourierCoefficient F.val 0 1 = _ := he
    _ = _ := by ring

lemma levelOne_cuspChart_eq (F : smoothL2Domain 1) (g : SL(2, ℤ)) :
    modularCuspChart (by norm_num : 0 < 1) F g = F.val := by
  funext z
  have hm : effectiveProjection g ∈ effectiveGamma0 1 := by rw [effectiveGamma0_one]; trivial
  have hh := F.property.1 ⟨effectiveProjection g, hm⟩ z
  have hd : widthDilation (by norm_num : 0 < 1) • z = z := by
    apply UpperHalfPlane.ext
    simp only [coe_widthDilation_smul, Nat.cast_one, one_mul]
  simpa only [Subgroup.mk_smul, effectiveProjection_smul, modularCuspChart, hd] using hh

/-- At level one the true all-cusp kernel is detected by the single original infinity mean. -/
theorem levelOne_allCuspidal_iff_mean_zero (F : smoothL2Domain 1)
    {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) :
    IsAllCuspidal (by norm_num : 0 < 1) F ↔ heightFourierCoefficient F.val 0 1 = 0 := by
  rw [allCuspidal_iff_cuspMeanCoefficient_zero (by norm_num : 0 < 1) F hr hF]
  simp only [cuspMeanCoefficient, levelOne_cuspChart_eq]
  exact ⟨fun h => h 1, fun h _ => h⟩

/-- A nonzero level-one residual eigenspace supplies an original eigenvector with the
actual Eisenstein Hecke eigenvalues at every prime. -/
theorem exists_levelOne_residual_Eisenstein_eigenvector (lam : ℝ)
    (h0 : 0 ≤ lam) (hlt : lam < 1 / 4)
    (hne : residualEigenSpace (by norm_num : 0 < 1) (lam : ℂ) ≠ ⊥) :
    ∃ u : residualEigenSpace (by norm_num : 0 < 1) (lam : ℂ), u.val ≠ 0 ∧
      ∀ p : ℕ, (hp : p.Prime) →
        heckeCorrespondence (by norm_num : 0 < 1) hp.pos u.val =
          infinityHeckeValue p (TauCetiPort.Smooth.complementaryOrder lam) • u.val := by
  let hN : 0 < (1 : ℕ) := by norm_num
  obtain ⟨χ, u, hu, -, he⟩ := exists_residual_jointEigenvector hN lam h0 hlt hne
  let v : originalEigenSpace hN (lam : ℂ) := ⟨u.val, u.property.1⟩
  let F := eigenSmooth hN lam h0 hlt.le v
  have hF : smoothL2Embedding 1 F = u.val := eigenSmooth_embedding hN lam h0 hlt.le v
  have hr : 0 < TauCetiPort.Smooth.complementaryOrder lam :=
    Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hLap : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - TauCetiPort.Smooth.complementaryOrder lam ^ 2 : ℝ) : ℂ) * F.val z := by
    intro z
    rw [TauCetiPort.Smooth.complementaryOrder_eigenvalue hlt.le]
    exact eigenSmooth_laplacian hN lam h0 hlt.le v z
  have hc : heightFourierCoefficient F.val 0 1 ≠ 0 := by
    intro hz
    have hcusp := (levelOne_allCuspidal_iff_mean_zero F hr hLap).mpr hz
    have hmem := smooth_mem_allCuspSurfaceSpace hN F hcusp
    rw [hF] at hmem
    exact hu (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmem u.property.2))
  refine ⟨u, hu, fun p hp => ?_⟩
  let q : GoodPrime 1 := ⟨p, hp, Nat.coprime_one_right p⟩
  have hT : smoothHeckeCorrespondence hN hp.pos F = χ q • F := by
    apply smoothL2Embedding_injective 1
    rw [smoothHeckeCorrespondence_embedding, map_smul, hF]
    exact he q
  have hv := heckeEigenvalue_of_infinityMean_ne_zero hN hp q.property.2 F hr hLap (χ q) hT hc
  rw [← hv]
  exact he q

end

end Erdos287.SpectralGap.Residual
