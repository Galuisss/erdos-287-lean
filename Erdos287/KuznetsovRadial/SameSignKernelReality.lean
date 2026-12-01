import Erdos287.KuznetsovRadial.SameSignKContinuation

/-! The actual native same-sign kernel is real at nonzero real frequency, via genuine K Abel integrals. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

lemma complexKIntegrand_conj_realOrder (t : ℝ) (z : ℂ) (v : ℝ) :
    conj (complexKIntegrand (2 * Complex.I * (t : ℂ)) z v) =
      complexKIntegrand (2 * Complex.I * (t : ℂ)) (conj z) v := by
  have hc : Complex.cosh ((2 * Complex.I * (t : ℂ)) * (v : ℂ)) =
      ((Real.cos (2 * t * v) : ℝ) : ℂ) := by
    rw [show (2 * Complex.I * (t : ℂ)) * (v : ℂ) =
      (((2 * t * v : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  simp only [complexKIntegrand, hc, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg]

lemma complexKIntegral_conj_realOrder (t : ℝ) (z : ℂ) :
    conj (complexKIntegral (2 * Complex.I * (t : ℂ)) z) =
      complexKIntegral (2 * Complex.I * (t : ℂ)) (conj z) := by
  rw [complexKIntegral, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall (fun v => complexKIntegrand_conj_realOrder t z v))

/-- Reality of the genuine native J kernel on the entire positive physical axis. -/
theorem conj_sameSignKernel_real_nonzero {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    conj (sameSignKernel (t : ℂ) x) = sameSignKernel (t : ℂ) x := by
  have hν : 2 * Complex.I * (t : ℂ) ∈ BesselConnection.orderStrip := by
    norm_num [BesselConnection.orderStrip, Complex.mul_re]
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * (t : ℂ))) ≠ 0 := by
    rw [show 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)
  let F : ℝ → ℂ := fun ε =>
    complexKIntegral (2 * Complex.I * (t : ℂ)) (((ε : ℂ) + Complex.I) * (x : ℂ)) +
      complexKIntegral (2 * Complex.I * (t : ℂ)) (((ε : ℂ) - Complex.I) * (x : ℂ))
  have hL : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (-sameSignKernel (t : ℂ) x)) :=
    complexKIntegral_boundary_sum_tendsto (Complex.ofReal_ne_zero.mpr ht) hν hs hx
  have hreal (ε : ℝ) : conj (F ε) = F ε := by
    simp only [F, map_add, complexKIntegral_conj_realOrder, map_mul, map_sub,
      Complex.conj_ofReal, Complex.conj_I]
    simp only [sub_neg_eq_add, ← sub_eq_add_neg]
    rw [add_comm]
  have hconj := (Complex.continuous_conj.tendsto _).comp hL
  have he : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (conj (-sameSignKernel (t : ℂ) x))) :=
    hconj.congr' (Eventually.of_forall hreal)
  have hh := tendsto_nhds_unique he hL
  simpa only [map_neg, neg_inj] using hh

end

end Erdos287.KuznetsovRadial
