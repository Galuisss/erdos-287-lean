module

public import Erdos287.SpectralResolution.All

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory SpectralResolution

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedBorelCalculus_real_scale (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (c : ℝ) (hfg : ∀ t, g t = c * f t)
    (u : H) : boundedBorelCalculus R hR g u = (c : ℂ) • boundedBorelCalculus R hR f u := by
  have hLp : (g.memLp (scalarMeasure R hR u)).toLp g =
      c • (f.memLp (scalarMeasure R hR u)).toLp f := by
    apply Lp.ext
    filter_upwards [(g.memLp (scalarMeasure R hR u)).coeFn_toLp,
      (f.memLp (scalarMeasure R hR u)).coeFn_toLp,
      Lp.coeFn_smul c ((f.memLp (scalarMeasure R hR u)).toLp f)] with t htG htF htS
    simp only [Pi.smul_apply, smul_eq_mul] at htS
    rw [htG, htS, htF]
    exact hfg t
  change cyclicIsometry R hR u ((g.memLp _).toLp g) =
    (c : ℂ) • cyclicIsometry R hR u ((f.memLp _).toLp f)
  rw [hLp, map_smul]
  exact (IsScalarTower.algebraMap_smul ℂ c _).symm

end

end Erdos287.SpectralGap
