import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Budget
import Erdos287.BesselTransform.MellinTwist
import Erdos287.RootDistributionReduction.PoissonMellinSource

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

def typeISecondWideProfile (r : ℕ) (Y u : ℝ) : ℂ :=
  DICutoff.schwartzPhi r ((u + Real.log Y) / 2 + 2)

theorem typeISecondWideProfile_support (r : ℕ) (Y : ℝ) :
    Function.support (typeISecondWideProfile r Y) ⊆ Icc (-3 - Real.log Y) (6 - Real.log Y) := by
  intro u hu
  have hn : DICutoff.phi r ((u + Real.log Y) / 2 + 2) ≠ 0 := by
    intro hz
    exact hu (by simp only [typeISecondWideProfile, DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
  have hh := DICutoff.support_phi_subset r hn
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

def typeISecondWideBump (r : ℕ) (Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) : BesselTransform.LogTest Y where
  profile := typeISecondWideProfile r Y
  smooth := ((DICutoff.schwartzPhi r).smooth ⊤).comp
    (((contDiff_id.add contDiff_const).div_const 2).add contDiff_const)
  compact := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (typeISecondWideProfile_support r Y)
  window u hu := by
    have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
    have hh := typeISecondWideProfile_support r Y hu
    have heq : Y * Real.exp u = Real.exp (u + Real.log Y) := by
      rw [Real.exp_add, Real.exp_log hY0]
      ring
    have he : Y * Real.exp u ≤ Real.exp 6 := by
      rw [heq]
      exact Real.exp_le_exp.mpr (by linarith [hh.2])
    refine ⟨?_, he.trans (Real.exp_le_exp.mpr (by norm_num)), ?_⟩
    · rw [heq]
      exact Real.exp_le_exp.mpr (by linarith [hh.1])
    · have h := (mul_le_mul_of_nonneg_right hY (Real.exp_nonneg u)).trans he
      nlinarith only [h, Real.exp_pos (6 : ℝ)]

theorem typeISecondWideBump_physical_one (r : ℕ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y)
    {x : ℝ} (hx : 0 < x) (hX : -2 ≤ Real.log (Y * x) ∧ Real.log (Y * x) ≤ 4) :
    (typeISecondWideBump r Y hY).physical x = 1 := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  have he : Real.log x + Real.log Y = Real.log (Y * x) := by
    rw [Real.log_mul hY0.ne' hx.ne']
    ring
  have hφ : DICutoff.phi r ((Real.log x + Real.log Y) / 2 + 2) = 1 := by
    rw [he]
    exact DICutoff.phi_eq_one ⟨by linarith [hX.1], by linarith [hX.2]⟩
  simp only [BesselTransform.LogTest.physical, ite_eq_left hx, typeISecondWideBump,
    typeISecondWideProfile, DICutoff.schwartzPhi_apply, hφ, Complex.ofReal_one]

attribute [local irreducible] DICutoff.order fixedSourceConstant

theorem typeISecondWideBump_budget {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) :
    BesselTransform.derivativeBudget (typeISecondWideBump DICutoff.order Y hY) ≤ fixedSourceConstant ^ 2 := by
  let f : ℝ → ℂ := fun u ↦ DICutoff.schwartzPhi DICutoff.order (u / 2 + 2)
  have hf : ContDiff ℝ ∞ f := ((DICutoff.schwartzPhi DICutoff.order).smooth ⊤).comp
    ((contDiff_id.div_const 2).add contDiff_const)
  have hs : tsupport f ⊆ Icc (-3 : ℝ) 6 := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    have hn : DICutoff.phi DICutoff.order (u / 2 + 2) ≠ 0 := by
      intro hz
      exact hu (by simp only [f, DICutoff.schwartzPhi_apply, hz, Complex.ofReal_zero])
    have hh := DICutoff.support_phi_subset DICutoff.order hn
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have hi (j : ℕ) (hj : j ∈ range 7) :
      (∫ u : ℝ, ‖iteratedDeriv j (typeISecondWideBump DICutoff.order Y hY).profile u‖) ≤
        9 * fixedSourceConstant := by
    have hj6 : j ≤ 6 := by have hh := mem_range.mp hj; omega
    have he : (typeISecondWideBump DICutoff.order Y hY).profile = fun u ↦ f (u + Real.log Y) := rfl
    rw [he, iteratedDeriv_comp_add_const, integral_add_right_eq_self (fun u ↦ ‖iteratedDeriv j f u‖)]
    have hz (u : ℝ) (hu : u ∉ Icc (-3 : ℝ) 6) : ‖iteratedDeriv j f u‖ = 0 := by
      have hn : u ∉ tsupport f := fun h ↦ hu (hs h)
      have hh : iteratedFDeriv ℝ j f u = 0 := Function.notMem_support.mp
        (fun h ↦ hn (support_iteratedFDeriv_subset j h))
      rw [iteratedDeriv_eq_iteratedFDeriv, hh]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    calc
      _ ≤ ∫ _u in Icc (-3 : ℝ) 6, fixedSourceConstant :=
        setIntegral_mono_on ((hf.continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport
          (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
            ((iteratedDeriv_tsupport_subset f j).trans hs))).norm.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc (fun u _ ↦ typeIFirstMellinWindow_derivative_fixed (hj6.trans (by norm_num)) u)
      _ = _ := by norm_num
  apply (sum_le_sum hi).trans
  simp only [BesselTransform.derivativeBudget, sum_const, card_range, nsmul_eq_mul]
  have hC : (63 : ℝ) ≤ fixedSourceConstant := by norm_num [fixedSourceConstant]
  convert mul_le_mul_of_nonneg_right hC (zero_le_one.trans fixedSourceConstant_one_le) using 1 <;> norm_num <;> ring

def typeISecondCSourceTest (a Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (s t : ℝ) : BesselTransform.LogTest Y :=
  scaledSourceLogTest (typeIFirstMellinDensity DICutoff.order 0 a s *
      typeISecondLogPhiDensity DICutoff.order t * geometricMellinPhase s 2)
    ((typeISecondWideBump DICutoff.order Y hY).mellinTwist (-2 * Real.pi * (s - t)))

end

end Erdos287.PairPrimeMoment
