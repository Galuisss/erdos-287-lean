import Erdos287.BesselConnection.DifferentialEquation
import Mathlib.Analysis.Calculus.MeanValue

/-! The normalized Wronskian for the modified Bessel equation on a positive interval. -/

namespace Erdos287.BesselConnection

noncomputable section

open Set Filter
open scoped Topology

/-- The normalization which is constant for two solutions of the same Bessel equation. -/
def wronskian (f fp g gp : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * (f x * gp x - fp x * g x)

theorem hasDerivAt_wronskian {ν : ℂ} {x : ℝ} (hx : 0 < x)
    {f fp g gp : ℝ → ℂ} {fpp gpp : ℂ}
    (hf : HasDerivAt f (fp x) x) (hfp : HasDerivAt fp fpp x)
    (hg : HasDerivAt g (gp x) x) (hgp : HasDerivAt gp gpp x)
    (hfODE : (x : ℂ) ^ 2 * fpp + (x : ℂ) * fp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * f x = 0)
    (hgODE : (x : ℂ) ^ 2 * gpp + (x : ℂ) * gp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * g x = 0) :
    HasDerivAt (wronskian f fp g gp) 0 x := by
  have hd := ((hasDerivAt_id x).ofReal_comp).mul ((hf.mul hgp).sub (hfp.mul hg))
  convert! hd using 1
  simp only [Complex.ofReal_one, id_eq, one_mul, Pi.mul_apply, Pi.sub_apply]
  symm
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  apply (mul_eq_zero.mp ?_).resolve_left hx0
  linear_combination f x * hgODE - g x * hfODE

/-- The normalized Wronskian is constant on every positive Bessel interval. -/
theorem wronskian_constant {ν : ℂ} {b : ℝ} {f fp fpp g gp gpp : ℝ → ℂ}
    (hf : ∀ x ∈ Ioo 0 b, HasDerivAt f (fp x) x)
    (hfp : ∀ x ∈ Ioo 0 b, HasDerivAt fp (fpp x) x)
    (hg : ∀ x ∈ Ioo 0 b, HasDerivAt g (gp x) x)
    (hgp : ∀ x ∈ Ioo 0 b, HasDerivAt gp (gpp x) x)
    (hfODE : ∀ x ∈ Ioo 0 b, (x : ℂ) ^ 2 * fpp x + (x : ℂ) * fp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * f x = 0)
    (hgODE : ∀ x ∈ Ioo 0 b, (x : ℂ) ^ 2 * gpp x + (x : ℂ) * gp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * g x = 0) :
    ∃ W : ℂ, ∀ x ∈ Ioo 0 b, wronskian f fp g gp x = W := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 b) :=
    hasDerivAt_wronskian (ν := ν) hx.1 (hf x hx) (hfp x hx) (hg x hx) (hgp x hx)
      (hfODE x hx) (hgODE x hx)
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) b).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)

/-- The endpoint limit fixes the normalized Wronskian on the whole interval. -/
theorem wronskian_eq_of_limit {ν : ℂ} {b : ℝ} (hb : 0 < b)
    {f fp fpp g gp gpp : ℝ → ℂ} {W : ℂ}
    (hf : ∀ x ∈ Ioo 0 b, HasDerivAt f (fp x) x)
    (hfp : ∀ x ∈ Ioo 0 b, HasDerivAt fp (fpp x) x)
    (hg : ∀ x ∈ Ioo 0 b, HasDerivAt g (gp x) x)
    (hgp : ∀ x ∈ Ioo 0 b, HasDerivAt gp (gpp x) x)
    (hfODE : ∀ x ∈ Ioo 0 b, (x : ℂ) ^ 2 * fpp x + (x : ℂ) * fp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * f x = 0)
    (hgODE : ∀ x ∈ Ioo 0 b, (x : ℂ) ^ 2 * gpp x + (x : ℂ) * gp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * g x = 0)
    (hlim : Tendsto (wronskian f fp g gp) (𝓝[>] 0) (𝓝 W)) :
    ∀ x ∈ Ioo 0 b, wronskian f fp g gp x = W := by
  obtain ⟨C, hC⟩ := wronskian_constant hf hfp hg hgp hfODE hgODE
  have he : wronskian f fp g gp =ᶠ[𝓝[>] 0] fun _ => C := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds]
      with x hx hxb
    exact hC x ⟨hx, hxb⟩
  have hCW : C = W := tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) hlim
  simpa only [hCW] using hC

end
end Erdos287.BesselConnection
