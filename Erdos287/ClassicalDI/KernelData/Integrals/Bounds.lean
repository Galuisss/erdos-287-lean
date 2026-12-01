import Erdos287.ClassicalDI.KernelData.Integrals.Marginals
import Erdos287.KernelIntegrals.Corrections

namespace Erdos287.ClassicalDI.KernelData.Integrals

noncomputable section

open Erdos287.KernelIntegrals

variable [Profile]

/-- The Jacobian in the coordinates `t = h y`: each retained coordinate gives
one factor of `h`, and each coordinate integrated before squaring gives two. -/
def scaledSmoothMoment (k : ℕ) (δ : ℝ) (m n : ℕ) : ℝ :=
  kernelScale k δ ^ (n + 2 * m) * smoothMoment k (kernelScale k δ) δ m n

theorem scaled_rectangle_identity {k : ℝ} {δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) (m n : ℕ) :
    kernelScale k δ ^ (n + 2 * m) * (Real.log k ^ (2 * m) * mass k ^ n) =
      tensorMoment k (kernelScale k δ) m n := by
  rw [tensorMoment_eq hk.le (kernelScale_pos hk hδ)]
  simp only [pow_add, mul_pow]
  ring

theorem scaledSmoothMoment_bounds {k m n : ℕ} {δ : ℝ} (hk : 4 ≤ k) (hδ : 0 < δ)
    (hlog : 72 ≤ Real.log k) (hm : m ≤ 2) (hmn : m + n ≤ k) :
    (1 - 324 / (Real.log k) ^ 2) * tensorMoment k (kernelScale k δ) m n ≤
        scaledSmoothMoment k δ m n ∧
      scaledSmoothMoment k δ m n ≤
        (1 + 10 / (k : ℝ)) * tensorMoment k (kernelScale k δ) m n := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 1 < k := by omega
  have hk1R : (1 : ℝ) < k := by exact_mod_cast hk1
  have hh : 0 ≤ kernelScale k δ ^ (n + 2 * m) := by positivity [kernelScale_pos hk1R hδ]
  have hr := scaled_rectangle_identity hk1R hδ m n
  constructor
  · have hb := smoothMoment_lower hk1 hδ (by omega : n ≤ k)
      (smoothing_margin_le hk1R hδ hlog hm (by exact_mod_cast hmn))
    have H := mul_le_mul_of_nonneg_left hb hh
    unfold scaledSmoothMoment
    rw [← hr]
    convert H using 1
    ring
  · have hb := (smoothMoment_upper (k := k) (m := m) (n := n) (by omega) (kernelScale k δ) δ).trans
      (rectangular_moment_correction hkR (by linarith) hm (by exact_mod_cast (by omega : n ≤ k)))
    have H := mul_le_mul_of_nonneg_left hb hh
    unfold scaledSmoothMoment
    rw [← hr]
    convert H using 1
    ring


end

end Erdos287.ClassicalDI.KernelData.Integrals
