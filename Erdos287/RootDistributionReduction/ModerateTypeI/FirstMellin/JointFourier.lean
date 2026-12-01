import Erdos287.RootDistributionReduction.PrefixZeroMode.ProductMellinFourier
import Erdos287.RootDistributionReduction.ModerateTypeI.LogWeightedProfile

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory
open scoped SchwartzMap FourierTransform

 theorem schwartz_log_phase_inversion (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    g (Real.log u) = ∫ t : ℝ, physicalLogPhase (2 * Real.pi * t) u * (𝓕 g) t := by
  have h := DFunLike.congr_fun (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) g) (Real.log u)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  calc
    _ = ∫ t : ℝ, Complex.exp (((2 * Real.pi * (t * Real.log u) : ℝ) : ℂ) * Complex.I) * (𝓕 g) t := by
      simpa only [RCLike.inner_apply, conj_trivial, smul_eq_mul,
        mul_assoc, mul_comm, mul_left_comm] using h.symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ by
        congr 1
        unfold physicalLogPhase
        congr 1
        push_cast
        ring

 theorem typeIFirstProductProfile_mellin (r : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ))
    {M v : ℝ} (hM : 0 < M) (hv : 0 < v) (u : ℝ) :
    DICutoff.schwartzPhi r (u / M) * g₁ (Real.log u) * star (g₂ (Real.log (u * v))) =
      ∫ s : ℝ, ∫ t : ℝ, productWindowMellinKernel g₁ g₂ M 1 v s t *
        twistedPhi r (2 * Real.pi * (s - t)) (u / M) := by
  by_cases hu : 0 < u
  · rw [schwartz_log_phase_inversion g₁ u, schwartz_log_phase_inversion g₂ (u * v),
      mul_assoc, integral_mul_star_integral, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s ↦ by
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ by
        dsimp only
        rw [star_mul]
        have hp := physicalLogPhase_window_pair s t hM hu (by norm_num : (0 : ℝ) < 1) hv
        simp only [mul_one] at hp
        dsimp only [productWindowMellinKernel, twistedPhi]
        calc
          _ = ((𝓕 g₁) s * star ((𝓕 g₂) t)) *
              (physicalLogPhase (2 * Real.pi * s) u * star (physicalLogPhase (2 * Real.pi * t) (u * v))) *
              DICutoff.schwartzPhi r (u / M) := by ring
          _ = _ := by rw [hp]; ring
  · have hphi : DICutoff.phi r (u / M) = 0 := DICutoff.phi_eq_zero_left
      ((div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) hM.le).trans (by norm_num))
    simp only [DICutoff.schwartzPhi_apply, hphi, Complex.ofReal_zero, zero_mul, twistedPhi, mul_zero, integral_zero]

 theorem typeIFirstProductProfile_fourier_mellin (r : ℕ) (g₁ g₂ ψ : 𝓢(ℝ, ℂ))
    {M v : ℝ} (hM : 0 < M) (hv : 0 < v)
    (hψ : ∀ u : ℝ, ψ u = DICutoff.schwartzPhi r (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) (a : ℝ) :
    (𝓕 ψ) a = ∫ s : ℝ, ∫ t : ℝ, productWindowMellinKernel g₁ g₂ M 1 v s t * (M : ℂ) *
      (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (s - t)))) (M * a) := by
  let F := productMellinFourierKernel r g₁ g₂ M 1 v a
  have hF := productMellinFourierKernel_integrable r g₁ g₂ hM 1 v a
  have he (x : ℝ) : Complex.exp (((-2 * Real.pi * x * a : ℝ) : ℂ) * Complex.I) * ψ x =
      ∫ p : ℝ × ℝ, F x p ∂(volume.prod volume) := by
    rw [hψ x, typeIFirstProductProfile_mellin r g₁ g₂ hM hv x]
    simp_rw [← integral_const_mul]
    exact (integral_prod _ (productMellinFourierKernel_section_integrable r g₁ g₂ M 1 v a x)).symm
  have ho := hF.integral_prod_right
  calc
    _ = ∫ x : ℝ, ∫ p : ℝ × ℝ, F x p ∂(volume.prod volume) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      simp only [smul_eq_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall he)
    _ = ∫ p : ℝ × ℝ, ∫ x : ℝ, F x p ∂volume ∂(volume.prod volume) := integral_integral_swap hF
    _ = _ := by
      rw [integral_prod _ ho]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s ↦ by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t ↦ productMellinFourierKernel_integral r g₁ g₂ hM 1 v a (s, t)

 def typeIHBLogWindowSchwartz (r : ℕ) {w L R : ℝ} (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (j i : ℕ) : 𝓢(ℝ, ℂ) :=
  if i = j + (j - 1) then typeILogWeightedWindowSchwartz r hw hL hR
  else typeILogWindowSchwartz r hw hL hR

 theorem typeIHBLogWindowSchwartz_apply (r : ℕ) {w L R : ℝ} (hw : 0 < w)
    (hL : 0 < L) (hR : 0 < R) (j i : ℕ) (s : ℝ) :
    typeIHBLogWindowSchwartz r hw hL hR j i s =
      (if i = j + (j - 1) then (s : ℂ) else 1) * (typeILongCutoff r w L R (Real.exp s) : ℂ) := by
  unfold typeIHBLogWindowSchwartz
  split_ifs <;> simp only [typeILogWeightedWindowSchwartz_apply, typeILogWindowSchwartz_apply,
    Complex.ofReal_mul, one_mul]

 theorem typeIJointSchwartz_eq_log_profiles (r : ℕ) {wM wX X Y P : ℝ}
    (hwM : 0 < wM) (hwX : 0 < wX) (hX : 0 < X) (hY : 0 < Y)
    (j i L R : ℕ) (hL : 0 < L) (hR : 0 < R) (hP : 0 < P)
    (hPL : P ≤ L) (hRP : (R : ℝ) ≤ 4 * P) {v : ℝ} (hv : 0 < v) (u : ℝ) :
    typeIJointSchwartz r hwM wX j i L R hL X Y v u =
      DICutoff.schwartzPhi r (u / P) *
        typeIHBLogWindowSchwartz r (L := (L : ℝ)) (R := (R : ℝ)) hwM (by exact_mod_cast hL) (by exact_mod_cast hR) j i (Real.log u) *
        star (typeILogWindowSchwartz r hwX hX hY (Real.log (u * v))) := by
  by_cases hu : 0 < u
  · rw [typeIJointSchwartz_apply, typeIJointCutoff, Complex.ofReal_mul,
      typeIHBLogWindowSchwartz_apply, typeILogWindowSchwartz_apply,
      Real.exp_log hu, Real.exp_log (mul_pos hu hv)]
    by_cases hz : typeILongCutoff r wM L R u = 0
    · simp only [hz, Complex.ofReal_zero, mul_zero, zero_mul]
    · have hLu : (L : ℝ) < u := lt_of_not_ge fun h ↦ hz (typeILongCutoff_zero_left r hwM h)
      have huR : u < (R : ℝ) := lt_of_not_ge fun h ↦ hz (typeILongCutoff_zero_right r hwM h)
      have hphi : DICutoff.phi r (u / P) = 1 := DICutoff.phi_eq_one
        ⟨(le_div_iff₀ hP).mpr (by linarith only [hPL, hLu]),
          (div_le_iff₀ hP).mpr (by linarith only [huR, hRP])⟩
      simp only [DICutoff.schwartzPhi_apply, hphi, Complex.ofReal_one, one_mul, Complex.star_def,
        Complex.conj_ofReal]
      ring
  · have hz : typeILongCutoff r wM L R u = 0 := typeILongCutoff_zero_left r hwM
      ((le_of_not_gt hu).trans (by exact_mod_cast hL.le))
    have hphi : DICutoff.phi r (u / P) = 0 := DICutoff.phi_eq_zero_left
      ((div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hu) hP.le).trans (by norm_num))
    simp only [typeIJointSchwartz_apply, typeIJointCutoff, hz, zero_mul, Complex.ofReal_zero,
      mul_zero, DICutoff.schwartzPhi_apply, hphi]

 theorem typeIJointSchwartz_fourier_mellin (r : ℕ) {wM wX X Y P : ℝ}
    (hwM : 0 < wM) (hwX : 0 < wX) (hX : 0 < X) (hY : 0 < Y)
    (j i L R : ℕ) (hL : 0 < L) (hR : 0 < R) (hP : 0 < P)
    (hPL : P ≤ L) (hRP : (R : ℝ) ≤ 4 * P) {v : ℝ} (hv : 0 < v) (a : ℝ) :
    (𝓕 (typeIJointSchwartz r hwM wX j i L R hL X Y v)) a =
      ∫ s : ℝ, ∫ t : ℝ,
        productWindowMellinKernel
          (typeIHBLogWindowSchwartz r (L := (L : ℝ)) (R := (R : ℝ)) hwM
            (by exact_mod_cast hL) (by exact_mod_cast hR) j i)
          (typeILogWindowSchwartz r hwX hX hY) P 1 v s t * (P : ℂ) *
          (𝓕 (twistedSchwartzPhi r (2 * Real.pi * (s - t)))) (P * a) :=
    typeIFirstProductProfile_fourier_mellin r _ _ _ hP hv
      (typeIJointSchwartz_eq_log_profiles r hwM hwX hX hY j i L R hL hR hP hPL hRP hv) a

end

end Erdos287.PairPrimeMoment
