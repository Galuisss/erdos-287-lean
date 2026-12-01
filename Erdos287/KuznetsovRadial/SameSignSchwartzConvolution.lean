import Erdos287.KuznetsovRadial.SameSignSchwartzGreen

/-! A full Fourier convolution resolution of the actual Abel energy for arbitrary Schwartz data. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma norm_schwartzHeatVector_uniform (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    ‖schwartzHeatVector F u‖ ≤ 2 * (SchwartzMap.seminorm ℂ 2 0) F := by
  apply (norm_schwartzHeatVector_le F u).trans
  calc
    _ ≤ (2 * (SchwartzMap.seminorm ℂ 2 0) F) * 1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))) (by positivity)
    _ = _ := mul_one _

def schwartzHeatConvolutionKernel (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) : ℂ :=
  (logTanhKernel (p.1 - p.2) : ℂ) * (schwartzHeatVector F p.1 * conj (schwartzHeatVector G p.2))

lemma schwartzHeatConvolutionKernel_eq_swap (F G : SchwartzMap ℝ ℂ) (p : ℝ × ℝ) :
    schwartzHeatConvolutionKernel F G p =
      convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (schwartzHeatVector F) (schwartzHeatVector G) p.swap := by
  rcases p with ⟨u, v⟩
  dsimp only [schwartzHeatConvolutionKernel, convolutionPairKernel, Prod.swap_prod_mk]
  rw [show v - u = -(u - v) by ring, logTanhKernel_neg]
  ring

theorem integrable_schwartzHeatConvolutionKernel (F G : SchwartzMap ℝ ℂ) :
    Integrable (schwartzHeatConvolutionKernel F G) (volume.prod volume) := by
  have hi := (integrable_convolutionPairKernel integrable_logTanhKernel.ofReal
    (integrable_schwartzHeatVector F) (continuous_schwartzHeatVector G).aestronglyMeasurable
    (norm_schwartzHeatVector_uniform G)).swap
  exact hi.congr (Eventually.of_forall (fun p => (schwartzHeatConvolutionKernel_eq_swap F G p).symm))

lemma integrable_schwartzHeatConvolutionKernel_fiber (F G : SchwartzMap ℝ ℂ) (u : ℝ) :
    Integrable (fun v : ℝ => schwartzHeatConvolutionKernel F G (u, v)) := by
  have hk : Integrable (fun v : ℝ => (logTanhKernel (u - v) : ℂ)) :=
    (integrable_logTanhKernel.ofReal : Integrable (fun v : ℝ => (logTanhKernel v : ℂ))).comp_sub_left u
  have hc : AEStronglyMeasurable (fun v : ℝ => conj (schwartzHeatVector G v)) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (continuous_schwartzHeatVector G).aestronglyMeasurable
  have hi := (hk.mul_bdd hc (Eventually.of_forall (fun v => by
    rw [Complex.norm_conj]
    exact norm_schwartzHeatVector_uniform G v))).const_mul (schwartzHeatVector F u)
  exact hi.congr (Eventually.of_forall (fun v => by dsimp only [schwartzHeatConvolutionKernel]; ring))

lemma schwartzHeatConvolutionKernel_quadrants (F G : SchwartzMap ℝ ℂ) (u v : ℝ) :
    (schwartzHeatConvolutionKernel F G (u, v) + schwartzHeatConvolutionKernel F G (u, -v)) +
      (schwartzHeatConvolutionKernel F G (-u, v) + schwartzHeatConvolutionKernel F G (-u, -v)) =
        (-2 : ℂ) * schwartzHeatLogDifferenceKernel F G (u, v) := by
  simp only [schwartzHeatConvolutionKernel, schwartzHeatLogDifferenceKernel, schwartzHeatVector_neg,
    map_neg, sub_neg_eq_add]
  rw [show -u - v = -(u + v) by ring, show -u + v = -(u - v) by ring,
    logTanhKernel_neg, logTanhKernel_neg, Complex.ofReal_sub]
  ring

theorem integral_schwartzHeatConvolutionKernel (F G : SchwartzMap ℝ ℂ) :
    (∫ p : ℝ × ℝ, schwartzHeatConvolutionKernel F G p ∂volume.prod volume) =
      (-2 : ℂ) * ∫ p : ℝ × ℝ, schwartzHeatLogDifferenceKernel F G p
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [integral_eq_positive_quadrants (integrable_schwartzHeatConvolutionKernel F G)
    (integrable_schwartzHeatConvolutionKernel_fiber F G)]
  simp_rw [schwartzHeatConvolutionKernel_quadrants, integral_const_mul]
  rw [← integral_prod _ (integrable_schwartzHeatLogDifferenceKernel F G)]

theorem schwartzAbelEnergy_eq_convolution (F G : SchwartzMap ℝ ℂ) :
    (∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
      conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t))) =
      -(1 / 4 : ℂ) * ∫ p : ℝ × ℝ, schwartzHeatConvolutionKernel F G p ∂volume.prod volume := by
  rw [schwartzAbelEnergy_eq_heatLogDifference, integral_schwartzHeatConvolutionKernel]
  ring

/-- The genuine Abel energy has its actual continuous Fourier multiplier, for arbitrary Schwartz data. -/
theorem schwartzAbelEnergy_eq_fourierPair (F G : SchwartzMap ℝ ℂ) :
    (∫ q : ℝ in Ioi 1, (q : ℂ) * ((∫ s : ℝ in Ioi q, schwartzAbelKernel F q s) *
      conj (∫ t : ℝ in Ioi q, schwartzAbelKernel G q t))) =
      -(1 / 4 : ℂ) * ∫ w : ℝ,
        (𝓕 (schwartzHeatVector F) w * 𝓕 (fun u : ℝ => (logTanhKernel u : ℂ)) w) *
          conj (𝓕 (schwartzHeatVector G) w) := by
  rw [schwartzAbelEnergy_eq_convolution]
  congr 1
  calc
    _ = ∫ p : ℝ × ℝ, convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (schwartzHeatVector F) (schwartzHeatVector G) p.swap ∂volume.prod volume :=
      integral_congr_ae (Eventually.of_forall (schwartzHeatConvolutionKernel_eq_swap F G))
    _ = ∫ p : ℝ × ℝ, convolutionPairKernel (fun u : ℝ => (logTanhKernel u : ℂ))
        (schwartzHeatVector F) (schwartzHeatVector G) p ∂volume.prod volume := integral_prod_swap _
    _ = _ := convolutionPairKernel_fourier (k := fun u : ℝ => (logTanhKernel u : ℂ))
      integrable_logTanhKernel.ofReal (integrable_schwartzHeatVector F) (integrable_schwartzHeatVector G)
      (integrable_schwartzHeatVector_fourier G) (continuous_schwartzHeatVector G) (norm_schwartzHeatVector_uniform G)

end

end Erdos287.KuznetsovRadial
