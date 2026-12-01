import Erdos287.KuznetsovRadial.SameSignSonineMoments
import Erdos287.KuznetsovRadial.SameSignKleinGordonDecomposition

/-! The actual native Sonine/Klein–Gordon cosine identity, proved by absolutely convergent Taylor integrals. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

/-- Exact finite Sonine identity for the physical Klein–Gordon cosine. -/
theorem cos_sqrt_eq_sonine (d p : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Complex.cos (((s * Real.sqrt (d ^ 2 + p ^ 2) : ℝ) : ℂ)) =
      Complex.cos (((d * s : ℝ) : ℂ)) - ((p : ℂ) ^ 2 * (s : ℂ) / 2) *
        ∫ r : ℝ in 0..s, Complex.cos (((d * r : ℝ) : ℂ)) *
          besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ) := by
  rw [cos_sqrt_eq_cos_add_mass_tail, integral_sonine_eq_tsum d p hs, sub_eq_add_neg,
    ← neg_mul, ← tsum_mul_left]
  congr 1
  exact tsum_congr (fun q => (integral_sonineJointTerm_eq_mass_tail d p s q).symm)

def sonineBesselKernel (p s r : ℝ) : ℂ :=
  besselSeries 1 ((-(p ^ 2 * (s ^ 2 - r ^ 2) / 4) : ℝ) : ℂ)

lemma continuous_sonineBesselKernel (p s : ℝ) : Continuous (sonineBesselKernel p s) := by
  have hF : Differentiable ℂ (besselSeries 1) := fun z => (hasDerivAt_besselSeries 1 z).differentiableAt
  exact hF.continuous.comp (by fun_prop)

lemma sonineBesselKernel_zero (p s : ℝ) :
    ((p : ℂ) ^ 2 * (s : ℂ) / 2) * sonineBesselKernel p s 0 = (p : ℂ) * nativeJNat 1 ((p * s : ℝ) : ℂ) := by
  rw [nativeJNat_eq_series]
  simp only [pow_one, sonineBesselKernel, zero_pow (by decide : 2 ≠ 0), sub_zero]
  have he : -((((p * s : ℝ) : ℂ)) / 2) ^ 2 = ((-(p ^ 2 * s ^ 2 / 4) : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  push_cast
  ring

end

end Erdos287.KuznetsovRadial
