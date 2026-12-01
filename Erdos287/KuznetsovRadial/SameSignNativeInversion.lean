import Erdos287.KuznetsovRadial.SameSignSearsInversion

/-! Fully expanded pointwise native J Sears–Titchmarsh inversion and actual absolute convergence. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

theorem integrable_sameSignSearsInverse {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => sameSignSearsWeight g t * sameSignKernel (t : ℂ) x) (Ioi 0) := by
  have hi := integrable_sameSignInverseIntegrand g hY (Real.log x)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [sameSignRegularLogKernel_eq ht.ne', Real.exp_log hx]

theorem continuousOn_sameSignSearsInverse {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    ContinuousOn (sameSignSearsInverse g) (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi (0 : ℝ)) := Real.continuousOn_log.mono
    (fun x hx => by simpa only [mem_compl_iff, mem_singleton_iff] using hx.ne')
  have hc : ContinuousOn (fun x : ℝ => sameSignSearsInverseLog g (Real.log x)) (Ioi 0) :=
    (continuous_sameSignSearsInverseLog g hY).comp_continuousOn hlog
  apply hc.congr
  intro x hx
  exact (sameSignSearsInverseLog_eq g hx).symm

/-- Complete source inversion with all terms written as native DI and native J transforms. -/
theorem physical_eq_native_sears_expansion {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {x : ℝ} (hx : 0 < x) :
    g.physical x =
      (∑' k : ℕ, (2 * ((2 * k + 1 : ℕ) : ℂ)) * holomorphicTransform g.physical (2 * k + 1) *
        Complex.besselJ ((2 * k + 1 : ℕ) : ℂ) (x : ℂ)) +
      (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0,
        (((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform g.physical (t : ℂ)) *
          sameSignKernel (t : ℂ) x := by
  exact physical_eq_neumann_add_searsInverse g hY hx

end

end Erdos287.KuznetsovRadial
