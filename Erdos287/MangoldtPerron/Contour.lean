import Erdos287.MangoldtPerron.Arithmetic
import Erdos287.MangoldtPerron.PoleInversion

/-! Actual Mangoldt sums split into their principal pole and corrected logarithmic derivative. -/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology

namespace Erdos287.MangoldtPerron

def poleIntegrand (x h : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s * Perron.boxKernel h s ^ 4 / (s * (s - 1))

lemma integrable_poleIntegrand {h x : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 400) (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ poleIntegrand x h (2 + t * I)) := by
  have hM : Integrable (fun t : ℝ ↦ mellin (fun y ↦ (poleWeight h 4 y : ℂ)) (2 + t * I)) :=
    verticalIntegrable_mellin_poleWeight hh hsmall 4
  have hxp : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + t * I)) :=
    (by fun_prop : Continuous (fun t : ℝ ↦ (2 : ℂ) + t * I)).const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))
  have hb : Integrable (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + t * I) *
      mellin (fun y ↦ (poleWeight h 4 y : ℂ)) (2 + t * I)) :=
    hM.bdd_mul (c := x ^ (2 : ℝ)) hxp.aestronglyMeasurable (.of_forall (fun t ↦ by
      rw [norm_cpow_eq_rpow_re_of_pos hx]; simp))
  apply hb.congr
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [mellin_poleWeight hh 4 (by simp)]
  dsimp [poleIntegrand]
  ring

lemma verticalIntegral_sub {f g : ℂ → ℂ} {σ : ℝ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    Perron.verticalIntegral (fun s ↦ f s - g s) σ =
      Perron.verticalIntegral f σ - Perron.verticalIntegral g σ := by
  rw [Perron.verticalIntegral_eq, Perron.verticalIntegral_eq, Perron.verticalIntegral_eq,
    integral_sub hf hg, mul_sub]

lemma verticalIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (σ : ℝ) :
    Perron.verticalIntegral (fun s ↦ c * f s) σ = c * Perron.verticalIntegral f σ := by
  rw [Perron.verticalIntegral_eq, Perron.verticalIntegral_eq, integral_const_mul]
  ring

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The real coefficient series is expressed using the actual regularized L-function. -/
lemma LSeries_mangoldt_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (mangoldtTwist χ) s =
      (if χ = 1 then 1 else 0) / (s - 1) - MangoldtKernel.correctedLogDeriv χ s := by
  have h := (PrincipalConductor.LSeriesHasSum_mangoldt_regular χ hs).LSeries_eq
  change LSeries (fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s = _
  simpa only [MangoldtKernel.correctedLogDeriv, sub_add_eq_sub_sub] using h

/-- The averaged finite Mangoldt sum equals the pole integral minus the corrected integral. -/
theorem smoothedPsi_eq_pole_sub {h x : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 400) (hx : 0 < x) :
    smoothedPsi χ h x = ((if χ = 1 then 1 else 0) : ℂ) *
      Perron.verticalIntegral (poleIntegrand x h) 2 -
      Perron.verticalIntegral (MangoldtKernel.integrand χ x h) 2 := by
  rw [smoothedPsi_eq_contour χ hh (by linarith : h ≤ 1) hx]
  have heq : Perron.verticalIntegral
      (fun s ↦ (x : ℂ) ^ s * (Perron.boxKernel h s ^ 4 / s) * LSeries (mangoldtTwist χ) s) 2 =
      Perron.verticalIntegral (fun s ↦ ((if χ = 1 then 1 else 0) : ℂ) * poleIntegrand x h s -
        MangoldtKernel.integrand χ x h s) 2 := by
    rw [Perron.verticalIntegral_eq, Perron.verticalIntegral_eq]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [LSeries_mangoldt_eq χ (by simp)]
    unfold poleIntegrand MangoldtKernel.integrand MangoldtKernel.correctedLogDeriv
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq]
  calc
    _ = Perron.verticalIntegral (fun s ↦ ((if χ = 1 then 1 else 0) : ℂ) * poleIntegrand x h s) 2 -
        Perron.verticalIntegral (MangoldtKernel.integrand χ x h) 2 := by
      apply verticalIntegral_sub
        (f := fun s ↦ ((if χ = 1 then 1 else 0) : ℂ) * poleIntegrand x h s)
        (g := MangoldtKernel.integrand χ x h) (σ := 2)
      · exact (integrable_poleIntegrand hh hsmall hx).const_mul _
      · exact MangoldtKernel.integrable_integrand χ hx hh hsmall (by norm_num) (by norm_num)
    _ = _ := by rw [verticalIntegral_const_mul]

/-- The explicit actual main term of the four-fold averaged Mangoldt sum. -/
theorem smoothedPsi_formula {h x : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 400) (hx : 1 ≤ x) :
    smoothedPsi χ h x = ((if χ = 1 then 1 else 0) : ℂ) *
      ((x : ℂ) * Perron.boxKernel h 1 ^ 4 - 1) -
      Perron.verticalIntegral (MangoldtKernel.integrand χ x h) 2 := by
  rw [smoothedPsi_eq_pole_sub χ hh hsmall (zero_lt_one.trans_le hx)]
  rw [show Perron.verticalIntegral (poleIntegrand x h) 2 =
      (x : ℂ) * Perron.boxKernel h 1 ^ 4 - 1 by exact pole_contour_formula hh hsmall hx 4]

end Erdos287.MangoldtPerron
