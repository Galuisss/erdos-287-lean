import Erdos287.KernelIntegrals.Probability

namespace Erdos287.KernelIntegrals

noncomputable section

open MeasureTheory Set

/-- Lebesgue measure on the actual `h(k-1)` coordinate box. -/
def boxMeasure (ι : Type*) [Fintype ι] (k h : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ volume.restrict (Ioc 0 (h * (k - 1)))

def rectangleTensor {ι : Type*} [Fintype ι] (h : ℝ) (y : ι → ℝ) : ℝ :=
  ∏ i, g (y i / h)

theorem integral_scaled_g {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) :
    (∫ y in 0..h * (k - 1), g (y / h)) = h * Real.log k := by
  rw [intervalIntegral.integral_comp_div g (ne_of_gt hh)]
  simp only [zero_div, mul_div_cancel_left₀ (k - 1) (ne_of_gt hh), smul_eq_mul]
  rw [integral_g hk]

theorem integral_scaled_g_sq {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) :
    (∫ y in 0..h * (k - 1), g (y / h) ^ 2) = h * mass k := by
  rw [intervalIntegral.integral_comp_div (fun y ↦ g y ^ 2) (ne_of_gt hh)]
  simp only [zero_div, mul_div_cancel_left₀ (k - 1) (ne_of_gt hh), smul_eq_mul]
  rw [integral_g_sq hk]

theorem integral_rectangleTensor {ι : Type*} [Fintype ι] {k h : ℝ}
    (hk : 1 ≤ k) (hh : 0 < h) :
    (∫ y, rectangleTensor h y ∂boxMeasure ι k h) = (h * Real.log k) ^ Fintype.card ι := by
  unfold rectangleTensor boxMeasure
  rw [integral_fintype_prod_eq_pow (fun x : ℝ ↦ g (x / h))]
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ h * (k - 1)),
    integral_scaled_g hk hh]

theorem integral_rectangleTensor_sq {ι : Type*} [Fintype ι] {k h : ℝ}
    (hk : 1 ≤ k) (hh : 0 < h) :
    (∫ y, rectangleTensor h y ^ 2 ∂boxMeasure ι k h) = (h * mass k) ^ Fintype.card ι := by
  unfold rectangleTensor boxMeasure
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ ↦ g (x / h) ^ 2)]
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ h * (k - 1)),
    integral_scaled_g_sq hk hh]

/-- Integrating out `m` coordinates before taking a square gives the rectangle's
`I`, `J`, or `L` integral for `m=0`, `1`, or `2`. -/
def tensorMoment (k h : ℝ) (m n : ℕ) : ℝ :=
  ∫ y : Fin n → ℝ,
    (∫ x : Fin m → ℝ, rectangleTensor h x * rectangleTensor h y
      ∂boxMeasure (Fin m) k h) ^ 2 ∂boxMeasure (Fin n) k h

theorem tensorMoment_eq {k h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) (m n : ℕ) :
    tensorMoment k h m n = (h * Real.log k) ^ (2 * m) * (h * mass k) ^ n := by
  unfold tensorMoment
  simp_rw [integral_mul_const, integral_rectangleTensor hk hh,
    Fintype.card_fin, mul_pow]
  rw [integral_const_mul]
  rw [integral_rectangleTensor_sq hk hh]
  simp only [Fintype.card_fin, ← pow_mul]
  rw [Nat.mul_comm m 2]
  simp only [mul_pow]

def rectangleI (k : ℕ) (h : ℝ) : ℝ := tensorMoment k h 0 k
def rectangleJ (k : ℕ) (h : ℝ) : ℝ := tensorMoment k h 1 (k - 1)
def rectangleL (k : ℕ) (h : ℝ) : ℝ := tensorMoment k h 2 (k - 2)

theorem rectangleI_eq {k : ℕ} {h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) :
    rectangleI k h = (h * mass k) ^ k := by
  rw [rectangleI, tensorMoment_eq (by exact_mod_cast hk) hh]
  simp

theorem rectangleJ_eq {k : ℕ} {h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) :
    rectangleJ k h = (h * Real.log k) ^ 2 * (h * mass k) ^ (k - 1) := by
  rw [rectangleJ, tensorMoment_eq (by exact_mod_cast hk) hh]

theorem rectangleL_eq {k : ℕ} {h : ℝ} (hk : 1 ≤ k) (hh : 0 < h) :
    rectangleL k h = (h * Real.log k) ^ 4 * (h * mass k) ^ (k - 2) := by
  rw [rectangleL, tensorMoment_eq (by exact_mod_cast hk) hh]

theorem rectangleI_pos {k : ℕ} {h : ℝ} (hk : 1 < k) (hh : 0 < h) :
    0 < rectangleI k h := by
  rw [rectangleI_eq hk.le hh]
  exact pow_pos (mul_pos hh (mass_pos (by exact_mod_cast hk))) _

theorem rectangle_J_ratio {k : ℕ} {h : ℝ} (hk : 1 < k) (hh : 0 < h) :
    rectangleJ k h / rectangleI k h = h * (Real.log k) ^ 2 / mass k := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast hk
  have hm : h * mass k ≠ 0 := ne_of_gt (mul_pos hh (mass_pos hkR))
  have hp : (h * mass k) ^ k = (h * mass k) ^ (k - 1) * (h * mass k) := by
    rw [← pow_succ, Nat.sub_add_cancel hk.le]
  rw [rectangleJ_eq hk.le hh, rectangleI_eq hk.le hh, hp]
  field_simp [ne_of_gt hh, ne_of_gt (mass_pos hkR)]

theorem rectangle_L_ratio {k : ℕ} {h : ℝ} (hk : 2 ≤ k) (hh : 0 < h) :
    rectangleL k h / rectangleI k h = (h * (Real.log k) ^ 2 / mass k) ^ 2 := by
  have hkR : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hm : h * mass k ≠ 0 := ne_of_gt (mul_pos hh (mass_pos hkR))
  have hp : (h * mass k) ^ k = (h * mass k) ^ (k - 2) * (h * mass k) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [rectangleL_eq (by omega) hh, rectangleI_eq (by omega) hh, hp]
  field_simp [ne_of_gt hh, ne_of_gt (mass_pos hkR)]

theorem scaled_rectangle_ratio {k δ : ℝ} (hk : 1 < k) :
    kernelScale k δ * (Real.log k) ^ 2 / mass k =
      ((9 / 10) * δ * Real.log k / mass k) / k := by
  unfold kernelScale
  field_simp [ne_of_gt (show 0 < k by linarith), ne_of_gt (Real.log_pos hk),
    ne_of_gt (mass_pos hk)]

theorem sieve_rectangle_J_ratio :
    (sieveDimension : ℝ) * rectangleJ sieveDimension sieveKernelH /
      rectangleI sieveDimension sieveKernelH = sieveKernelT := by
  have hk : 1 < sieveDimension := by have := sieveDimension_ge_26; omega
  rw [mul_div_assoc, rectangle_J_ratio hk sieveKernelH_pos]
  change (sieveDimension : ℝ) *
      (kernelScale sieveDimension sieveDelta * (Real.log sieveDimension) ^ 2 /
        mass sieveDimension) = sieveKernelT
  rw [scaled_rectangle_ratio (by exact_mod_cast hk)]
  change (sieveDimension : ℝ) * (sieveKernelT / (sieveDimension : ℝ)) = sieveKernelT
  exact mul_div_cancel₀ _ (ne_of_gt (by exact_mod_cast sieveDimension_pos : (0 : ℝ) < sieveDimension))

theorem sieve_rectangle_L_ratio :
    rectangleL sieveDimension sieveKernelH / rectangleI sieveDimension sieveKernelH =
      (sieveKernelT / (sieveDimension : ℝ)) ^ 2 := by
  have hk : 2 ≤ sieveDimension := by have := sieveDimension_ge_26; omega
  rw [rectangle_L_ratio hk sieveKernelH_pos]
  congr 1
  exact scaled_rectangle_ratio (by exact_mod_cast (by omega : 1 < sieveDimension))

end

end Erdos287.KernelIntegrals
