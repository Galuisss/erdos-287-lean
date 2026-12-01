import Erdos287.KuznetsovRadial.SameSignGreenEnergy

/-! Exact positive hyperbolic coordinates for the genuine Abel-energy integrals. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma cosh_image_positive : Real.cosh '' Ioi (0 : ℝ) = Ioi 1 := by
  ext s
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.one_lt_cosh.mpr hu.ne'
  · intro hs
    exact ⟨Real.arcosh s, Real.arcosh_pos hs, Real.cosh_arcosh hs.le⟩

theorem integral_cosh_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ s : ℝ in Ioi 1, f s) = ∫ u : ℝ in Ioi 0, Real.sinh u • f (Real.cosh u) := by
  have hh := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_cosh u).hasDerivWithinAt)
    (Real.cosh_injOn.mono Ioi_subset_Ici_self) f
  rw [cosh_image_positive] at hh
  rw [hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [abs_of_pos (Real.sinh_pos_iff.mpr hu)]

theorem integrable_cosh_positive_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    IntegrableOn f (Ioi 1) ↔ IntegrableOn (fun u : ℝ => Real.sinh u • f (Real.cosh u)) (Ioi 0) := by
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_cosh u).hasDerivWithinAt)
    (Real.cosh_injOn.mono Ioi_subset_Ici_self) f
  rw [cosh_image_positive] at hh
  exact hh.trans (integrable_congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [abs_of_pos (Real.sinh_pos_iff.mpr hu)]))

lemma symmetricAbelGreen_eq_zero_of_left_le {s t : ℝ} (hs : s ≤ 1) : symmetricAbelGreen s t = 0 := by
  have hh : Ioc (1 : ℝ) (min s t) = ∅ := Ioc_eq_empty_of_le ((min_le_left s t).trans hs)
  simp only [symmetricAbelGreen, hh, setIntegral_empty]

lemma symmetricAbelGreen_eq_zero_of_right_le {s t : ℝ} (ht : t ≤ 1) : symmetricAbelGreen s t = 0 := by
  rw [symmetricAbelGreen_comm]
  exact symmetricAbelGreen_eq_zero_of_left_le ht

theorem integral_schwartzAbelGreenEnergyKernel_positive (F G : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel F G p ∂volume.prod volume) =
      ∫ s : ℝ in Ioi 1, ∫ t : ℝ in Ioi 1, (symmetricAbelGreen s t : ℂ) * (F s * conj (G t)) := by
  have he : schwartzAbelGreenEnergyKernel F G =
      (Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ)).indicator (schwartzAbelGreenEnergyKernel F G) := by
    funext p
    by_cases hs : 1 < p.1 <;> by_cases ht : 1 < p.2
    · simp [hs, ht]
    · simp [schwartzAbelGreenEnergyKernel, symmetricAbelGreen_eq_zero_of_right_le (le_of_not_gt ht), hs, ht]
    · simp [schwartzAbelGreenEnergyKernel, symmetricAbelGreen_eq_zero_of_left_le (le_of_not_gt hs), hs, ht]
    · simp [schwartzAbelGreenEnergyKernel, symmetricAbelGreen_eq_zero_of_left_le (le_of_not_gt hs), hs, ht]
  have hi := (integrable_schwartzAbelGreenEnergyKernel F G).restrict
    (s := Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ))
  rw [he, integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi), ← Measure.prod_restrict]
  exact integral_prod _ (by simpa only [Measure.prod_restrict] using hi)

theorem integral_schwartzAbelGreenEnergyKernel_hyperbolic (F G : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ × ℝ, schwartzAbelGreenEnergyKernel F G p ∂volume.prod volume) =
      ∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0,
        (symmetricAbelGreen (Real.cosh u) (Real.cosh v) : ℂ) *
          ((Real.sinh u • F (Real.cosh u)) * conj (Real.sinh v • G (Real.cosh v))) := by
  rw [integral_schwartzAbelGreenEnergyKernel_positive,
    integral_cosh_positive (fun s : ℝ => ∫ t : ℝ in Ioi 1, (symmetricAbelGreen s t : ℂ) * (F s * conj (G t)))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [integral_cosh_positive, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

end

end Erdos287.KuznetsovRadial
