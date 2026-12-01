module

public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace Erdos287.SpectralGap

noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact squared norm of the tail of a genuine Hilbert basis expansion. -/
theorem hasSum_hilbert_tail_norm_sq [DecidableEq ι] (b : HilbertBasis ι ℂ H) (I : Finset ι) (x : H) :
    HasSum (fun i => if i ∈ I then 0 else ‖b.repr x i‖ ^ 2)
      (‖x - ∑ i ∈ I, b.repr x i • b i‖ ^ 2) := by
  classical
  let y := x - ∑ i ∈ I, b.repr x i • b i
  have hrepr : b.repr y = b.repr x - ∑ i ∈ I, lp.single 2 i (b.repr x i) := by
    dsimp only [y]
    simp only [map_sub, map_sum, map_smul, b.repr_self, ← lp.single_smul, smul_eq_mul, mul_one]
  have hcoord (i : ι) : b.repr y i = if i ∈ I then 0 else b.repr x i := by
    rw [hrepr]
    simp only [lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_single, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_pi_single]
    split_ifs <;> simp
  have hs := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr y)
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  rw [b.repr.norm_map] at hs
  convert hs using 1
  funext i
  rw [hcoord]
  split_ifs <;> simp

end

end Erdos287.SpectralGap
