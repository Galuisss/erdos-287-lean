module

public import Erdos287.SpectralGap.AllCuspPacking
public import Erdos287.MaassPoincare.CuspTransport.Covariance

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

/-- Every actual modular cusp has an integral period dividing the level. -/
lemma conjugate_level_translation_mem_Gamma0 (N : ℕ) (g : SL(2, ℤ)) (k : ℤ) :
    g * ModularGroup.T ^ ((N : ℤ) * k) * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N := by
  have ht : ModularGroup.T ^ ((N : ℤ) * k) ∈ CongruenceSubgroup.Gamma N := by
    simpa only [Int.natAbs_natCast] using
      CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N : ℤ) ((N : ℤ) * k) (dvd_mul_right _ _)
  have hc := (CongruenceSubgroup.Gamma_normal N).conj_mem _ ht g
  exact (CongruenceSubgroup.Gamma0_mem).mpr ((CongruenceSubgroup.Gamma_mem.mp hc).2.2.1)

theorem modular_cusp_period (N : ℕ) (F : smoothL2Domain N) (g : SL(2, ℤ)) (k : ℤ)
    (z : UpperHalfPlane) :
    F.val (g • ((((N : ℤ) * k : ℤ) : ℝ) +ᵥ z)) = F.val (g • z) := by
  have hh := invariant_gamma_of_effective F.property.1
    ⟨g * ModularGroup.T ^ ((N : ℤ) * k) * g⁻¹, conjugate_level_translation_mem_Gamma0 N g k⟩ (g • z)
  simpa only [mul_smul, inv_smul_smul, UpperHalfPlane.modular_T_zpow_smul] using hh

/-- Concrete determinant-one dilation providing a common width-one coordinate at every cusp. -/
def widthDilation {N : ℕ} (hN : 0 < N) : SL(2, ℝ) :=
  ⟨!![Real.sqrt (N : ℝ), 0; 0, (Real.sqrt (N : ℝ))⁻¹], by
    have hs : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN)
    simp [Matrix.det_fin_two_of, hs]⟩

lemma coe_widthDilation_smul {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    ((widthDilation hN • z : UpperHalfPlane) : ℂ) = (N : ℂ) * z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((Real.sqrt (N : ℝ) : ℂ) * z + 0) /
    (0 * z + ((Real.sqrt (N : ℝ))⁻¹ : ℝ))) = (N : ℂ) * z
  simp only [mul_zero, zero_mul, zero_add, add_zero, Complex.ofReal_inv, div_inv_eq_mul]
  have hs : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  calc
    _ = (Real.sqrt (N : ℝ) : ℂ) ^ 2 * z := by ring
    _ = _ := by rw [hs]

lemma widthDilation_translate {N : ℕ} (hN : 0 < N) (k : ℤ) (z : UpperHalfPlane) :
    widthDilation hN • ((k : ℝ) +ᵥ z) =
      (((N : ℤ) * k : ℤ) : ℝ) +ᵥ (widthDilation hN • z) := by
  apply UpperHalfPlane.ext
  simp only [coe_widthDilation_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_natCast]
  push_cast
  ring

/-- The actual width-one chart at an arbitrary integral modular cusp. -/
def modularCuspChart {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ)) :
    UpperHalfPlane → ℂ := fun z => F.val (g • (widthDilation hN • z))

lemma modularCuspChart_periodic {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ))
    (k : ℤ) (z : UpperHalfPlane) :
    modularCuspChart hN F g ((k : ℝ) +ᵥ z) = modularCuspChart hN F g z := by
  unfold modularCuspChart
  rw [widthDilation_translate]
  exact modular_cusp_period N F g k _

lemma modularCuspChart_coordinateSmooth {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ)) :
    CoordinateSmooth (modularCuspChart hN F g) :=
  coordinateSmooth_realMobius (F.property.2.1.mobius g) (widthDilation hN)

lemma widthDilation_measurePreserving {N : ℕ} (hN : 0 < N) :
    MeasurePreserving (widthDilation hN • · : UpperHalfPlane → UpperHalfPlane) volume volume := by
  change MeasurePreserving (Matrix.SpecialLinearGroup.mapGL ℝ (widthDilation hN) • · :
    UpperHalfPlane → UpperHalfPlane) volume volume
  exact measurePreserving_smul _ _

end

end Erdos287.SpectralGap
