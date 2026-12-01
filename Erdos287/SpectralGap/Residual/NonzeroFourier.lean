import Erdos287.SpectralGap.Residual.InfinityMean
import Erdos287.SpectralGap.Hecke.CoefficientShape
import Erdos287.SpectralGap.Hecke.CoefficientRecurrence
import Erdos287.SpectralGap.Hecke.ReflectionFourier
import Erdos287.SpectralGap.Hecke.ParityCoefficients
import Erdos287.SpectralGap.Hecke.FirstIndexArithmetic

namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare Hecke SpectralProbe
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma heightFunction_fourier (φ : ℝ → ℂ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (fun z => φ z.im) n y = if n = 0 then φ y else 0 := by
  have hh := TauCetiPort.Smooth.heightFourierCoefficient_add_height
    (F := fun _ => 0) continuous_const φ n hy
  simpa only [zero_add, heightFourierCoefficient, zero_mul, intervalIntegral.integral_zero] using hh

/-- A true smooth periodic function whose nonzero modes vanish equals its actual height mean. -/
lemma eq_heightMean_of_nonzeroFourier_zero {N : ℕ} (F : smoothL2Domain N)
    (hF : ∀ (n : ℤ), n ≠ 0 → ∀ y, 0 < y → heightFourierCoefficient F.val n y = 0)
    (z : UpperHalfPlane) : F.val z = heightFourierCoefficient F.val 0 z.im := by
  let G : UpperHalfPlane → ℂ := fun w => heightFourierCoefficient F.val 0 w.im
  have hrow : Continuous (fun x : ℝ => G (horocyclePoint x z.im z.im_pos)) := by
    simpa only [G, horocyclePoint_im] using
      (continuous_const : Continuous (fun _ : ℝ => heightFourierCoefficient F.val 0 z.im))
  have hperiod : ∀ (k : ℤ) w, G ((k : ℝ) +ᵥ w) = G w := by
    intros
    simp only [G, UpperHalfPlane.vadd_im]
  have he (n : ℤ) : heightFourierCoefficient F.val n z.im = heightFourierCoefficient G n z.im := by
    rw [heightFunction_fourier _ n z.im_pos]
    by_cases hn : n = 0
    · simp only [hn, ite_true]
    · rw [ite_eq_right hn, hF n hn z.im z.im_pos]
  have hh := TauCetiPort.Smooth.horocycle_eq_of_fourier_eq z.im_pos
    (F.property.2.1.continuous.comp (horocyclePoint_continuous z.im_pos))
    hrow (smooth_horizontal_periodic F) hperiod he z.re
  have hz : horocyclePoint z.re z.im z.im_pos = z := by
    apply UpperHalfPlane.ext
    exact Complex.ext rfl rfl
  simpa only [hz] using hh

/-- A positive height-power function invariant under the actual lower unipotent of `Γ₀(N)`
vanishes. -/
theorem eq_zero_of_heightPower {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {a : ℝ} (ha : 0 < a) (c : ℂ)
    (hF : ∀ z, F.val z = c * ZeroMode.power a z.im) : F = 0 := by
  let γ : CongruenceSubgroup.Gamma0 N :=
    ⟨⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩,
      CongruenceSubgroup.Gamma0_mem.mpr (by simp)⟩
  let z := horocyclePoint 0 1 zero_lt_one
  have him : (γ.val • z).im = 1 / ((N : ℝ) ^ 2 + 1) := by
    change ((γ.val • z : UpperHalfPlane) : ℂ).im = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, z, horocyclePoint, Complex.div_im, Complex.normSq_apply]
    ring
  have hinv := invariant_gamma_of_effective F.property.1 γ z
  rw [hF, hF, him] at hinv
  have hc : c = 0 := by
    by_contra hc
    have hp : ZeroMode.power a (1 / ((N : ℝ) ^ 2 + 1)) = 1 := by
      apply mul_left_cancel₀ hc
      simpa only [z, horocyclePoint_im, ZeroMode.power_one, mul_one] using hinv
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hden : 1 < (N : ℝ) ^ 2 + 1 := by nlinarith
    have hlt : (1 / ((N : ℝ) ^ 2 + 1)) ^ a < 1 :=
      Real.rpow_lt_one (by positivity)
        ((div_lt_iff₀ (by positivity : 0 < (N : ℝ) ^ 2 + 1)).mpr (by linarith)) ha
    have heq : (1 / ((N : ℝ) ^ 2 + 1)) ^ a = 1 := Complex.ofReal_injective hp
    linarith
  apply Subtype.ext
  funext w
  change F.val w = 0
  simpa only [hc, zero_mul] using hF w

/-- Every nonzero original positive small eigenvector has a nonzero genuine Fourier mode,
including every residual eigenvector. -/
theorem exists_nonzero_fullCoefficient_of_positive {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (hu : u.val ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ exceptionalCoefficient hN u.val r n ≠ 0 := by
  let F := TauCetiPort.Smooth.originalEigenvectorSmoothRepresentative hN u hr.le
    (hr'.le.trans (by norm_num)) heig
  have hF : smoothL2Embedding N F = u.val :=
    TauCetiPort.Smooth.originalEigenvectorSmoothRepresentative_embedding hN u hr.le
      (hr'.le.trans (by norm_num)) heig
  have hLap : ∀ z, hyperbolicLaplacian F.val z = ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z :=
    TauCetiPort.Smooth.originalEigenfunction_laplacian hN u hr.le (hr'.le.trans (by norm_num)) heig
  by_contra hh
  push Not at hh
  have hfour : ∀ n : ℤ, n ≠ 0 → ∀ y, 0 < y → heightFourierCoefficient F.val n y = 0 := by
    intro n hn y hy
    rw [smoothEigenvector_fourier_fullCoefficient hN u hr.le (hr'.le.trans (by norm_num))
      heig F hF hn hy, hh n hn, mul_zero, zero_mul]
  have hz : F = 0 := by
    apply eq_zero_of_heightPower hN F (sub_pos.mpr hr') (heightFourierCoefficient F.val 0 1)
    intro z
    rw [eq_heightMean_of_nonzeroFourier_zero F hfour z, infinityMean_eq_power hN F hr hLap z.im_pos]
  apply hu
  rw [← hF, hz, map_zero]

/-- At level one every genuine positive small parity eigenfunction jointly diagonal for
the prime-Hecke maps has nonzero original first Fourier coefficient. -/
theorem levelOne_firstCoefficient_ne_zero
    (u : (surfaceLaplacian (by norm_num : 0 < 1)).domain) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 2)
    (heig : surfaceLaplacian (by norm_num : 0 < 1) u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (hu : u.val ≠ 0) (F : smoothL2Domain 1) (hF : smoothL2Embedding 1 F = u.val)
    (δ : ℂ) (hδ : δ ≠ 0) (hR : ∀ z, F.val (Reflection.halfPlane z) = δ * F.val z)
    (hT : ∀ (p : ℕ), (hp : p.Prime) → ∃ χ : ℂ,
      heckeCorrespondence (by norm_num : 0 < 1) hp.pos u.val = χ • u.val) :
    exceptionalCoefficient (by norm_num : 0 < 1) u.val r 1 ≠ 0 := by
  let hN : 0 < (1 : ℕ) := by norm_num
  let ρ := exceptionalCoefficient hN u.val r
  have hrle : r ≤ 1 := hr'.le.trans (by norm_num)
  have hpositive : ∃ n : ℕ, 0 < n ∧ ρ n ≠ 0 := by
    obtain ⟨n, hn, hρ⟩ := exists_nonzero_fullCoefficient_of_positive hN u hr hr' heig hu
    have hex : ∃ m : ℤ, 0 < m ∧ ρ m ≠ 0 := by
      rcases lt_or_gt_of_ne hn with hnneg | hnpos
      · refine ⟨-n, neg_pos.mpr hnneg, ?_⟩
        have he := smoothEigenvector_reflectionCoefficient hN u hr.le hrle heig F hF δ hR n
        change ρ (-n) = δ * ρ n at he
        rw [he]
        exact mul_ne_zero hδ hρ
      · exact ⟨n, hnpos, hρ⟩
    obtain ⟨m, hm, hρ⟩ := hex
    refine ⟨m.toNat, by omega, ?_⟩
    simpa only [Int.toNat_of_nonneg hm.le] using hρ
  let n₀ := Nat.find hpositive
  have hn₀ : 0 < n₀ ∧ ρ n₀ ≠ 0 := Nat.find_spec hpositive
  have hsmall (m : ℕ) (hm : m < n₀) : ρ m = 0 := by
    by_cases hm0 : m = 0
    · subst m
      exact TauCetiPort.Smooth.exceptionalCoefficient_zero hN u.val r
    · by_contra hρ
      exact Nat.find_min hpositive hm ⟨Nat.pos_of_ne_zero hm0, hρ⟩
  have hfirst : n₀ = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp
    obtain ⟨χ, hχ⟩ := hT p hp
    apply least_nonzero_not_dvd_of_recurrence (fun m : ℕ => ρ m) χ p n₀
      hp.one_lt hn₀.1 hn₀.2 hsmall
    intro m hm
    have he := surfaceEigenvector_hecke_fullCoefficient hN hp (Nat.coprime_one_right p) u hr.le hrle
      heig F hF χ hχ (n := (m : ℤ)) (by exact_mod_cast hm.ne')
    simpa only [Nat.cast_mul, Int.natCast_ediv, Int.natCast_dvd_natCast] using he
  simpa only [hfirst, Nat.cast_one] using hn₀.2

end

end Erdos287.SpectralGap.Residual
