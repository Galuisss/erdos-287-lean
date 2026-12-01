import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Raw

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin DoubleHeight
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

def typeISecondCCompactModuli (u v : ℕ) (C : ℝ) : Finset (MixedModulus u v) := by
  classical
  exact (Finset.Icc (1 : ℕ) ⌈5 * C⌉₊).subtype (fun c ↦ 0 < v * c ∧ IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ))

theorem mem_typeISecondCCompactModuli {u v : ℕ} {C : ℝ} (q : MixedModulus u v) :
    q ∈ typeISecondCCompactModuli u v C ↔ 1 ≤ q.val ∧ q.val ≤ ⌈5 * C⌉₊ := by
  classical
  exact (Finset.mem_subtype (p := fun c : ℕ ↦ 0 < v * c ∧ IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ))
    (s := Finset.Icc (1 : ℕ) ⌈5 * C⌉₊) (a := q)).trans Finset.mem_Icc

def typeISecondCPrimitiveKernel {u v : ℕ} (D C ε h : ℝ) (q : MixedModulus u v) : ℂ :=
  DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C) *
    (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (ε * D * h / ((v : ℝ) * q.val))

theorem typeISecondCPrimitiveKernel_zero_outside_compact {u v : ℕ} {C : ℝ}
    (hC : 0 < C) (D ε h : ℝ) (q : MixedModulus u v) (hq : q ∉ typeISecondCCompactModuli u v C) :
    typeISecondCPrimitiveKernel D C ε h q = 0 := by
  have hc : 0 < q.val := by have hh := q.property.1; nlinarith
  have hn : ⌈5 * C⌉₊ < q.val := by
    by_contra hh
    exact hq ((mem_typeISecondCCompactModuli q).mpr ⟨hc, by omega⟩)
  have hceil : 5 * C ≤ (⌈5 * C⌉₊ : ℝ) := Nat.le_ceil _
  have hqR : (⌈5 * C⌉₊ : ℝ) < q.val := by exact_mod_cast hn
  have hr : 5 ≤ (q.val : ℝ) / C := (le_div_iff₀ hC).mpr (by linarith)
  simp only [typeISecondCPrimitiveKernel, DICutoff.schwartzPhi_apply,
    DICutoff.phi_eq_zero_right hr, Complex.ofReal_zero, zero_mul]

theorem typeISecondCSourceTest_zero_small (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y)
    (s t : ℝ) {x : ℝ} (hx : 0 < x) (hsmall : x < Real.exp (-10) / Y) :
    (typeISecondCSourceTest a Y hY s t).physical x = 0 := by
  have hY0 : 0 < Y := (by positivity : (0 : ℝ) < 100 * Real.exp 6).trans_le hY
  rw [LogTest.physical, ite_eq_left hx]
  by_contra hn
  have hh := (typeISecondCSourceTest a Y hY s t).window (Real.log x) hn
  rw [Real.exp_log hx] at hh
  have hlo : Real.exp (-10) / Y ≤ x := (div_le_iff₀ hY0).mpr (by nlinarith [hh.1])
  exact (not_lt_of_ge hlo) hsmall

set_option maxHeartbeats 600000 in
theorem typeISecondCPrimitiveKernel_zero_outside_physical {u v m n : ℕ} {U V D C P Q Y ε : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n)
    (hU : 0 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (huU : U ≤ u ∧ (u : ℝ) ≤ 2 * U) (hvV : V ≤ v ∧ (v : ℝ) ≤ 2 * V)
    (hmP : P ≤ m ∧ (m : ℝ) ≤ 2 * P) (hnQ : Q ≤ n ∧ (n : ℝ) ≤ 2 * Q)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (q : MixedModulus u v)
    (hq : q ∉ mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY)))) :
    typeISecondCPrimitiveKernel D C ε m q = 0 := by
  have hc : 0 < (q.val : ℝ) := by
    have hc : 0 < q.val := by have hh := q.property.1; nlinarith
    exact_mod_cast hc
  have hx : 0 < typeISecondPhysicalArgument u v q.val m n := by
    rw [typeISecondPhysicalArgument_nat]
    exact mixedPhysicalArgument_pos hu (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q
  have hsmall : typeISecondPhysicalArgument u v q.val m n < Real.exp (-10) / Y := by
    rw [typeISecondPhysicalArgument_nat]
    exact lt_of_not_ge (fun h ↦ hq ((mem_mixedPhysicalModuli_iff hu hv
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') _ q).mpr h))
  unfold typeISecondCPrimitiveKernel
  rw [typeISecond_c_profile_dyadic_complex hY hU hV hP hQ hC huU hvV hc hmP hnQ hscale]
  simp only [typeISecondCSourceTest_zero_small _ hY _ _ hx hsmall, mul_zero, integral_zero]

set_option maxHeartbeats 600000 in
theorem typeISecondCPrimitive_complete {u v m n : ℕ} {U V D C P Q Y ε : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) (hn : 0 < n)
    (hU : 0 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (huU : U ≤ u ∧ (u : ℝ) ≤ 2 * U) (hvV : V ≤ v ∧ (v : ℝ) ≤ 2 * V)
    (hmP : P ≤ m ∧ (m : ℝ) ≤ 2 * P) (hnQ : Q ≤ n ∧ (n : ℝ) ≤ 2 * Q)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (J : MixedModulus u v → ℂ) :
    (∑ q ∈ typeISecondCCompactModuli u v C, J q * typeISecondCPrimitiveKernel D C ε m q) =
      ∑ q ∈ mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) hu hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY))),
        J q * typeISecondCPrimitiveKernel D C ε m q := by
  classical
  let T := mixedPhysicalModuli (n := (n : ℤ)) (m := (m : ℤ)) hu hv
    (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
    (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY)))
  calc
    _ = ∑ q ∈ typeISecondCCompactModuli u v C ∩ T, J q * typeISecondCPrimitiveKernel D C ε m q := by
      apply (sum_subset inter_subset_left ?_).symm
      intro q hq hqn
      have hnT : q ∉ T := fun ht ↦ hqn (mem_inter.mpr ⟨hq, ht⟩)
      rw [typeISecondCPrimitiveKernel_zero_outside_physical hu hv hm hn hU hV hC hP hQ hY
        huU hvV hmP hnQ hscale q hnT, mul_zero]
    _ = _ := by
      apply sum_subset inter_subset_right
      intro q hq hqn
      have hnC : q ∉ typeISecondCCompactModuli u v C := fun hc ↦ hqn (mem_inter.mpr ⟨hc, hq⟩)
      rw [typeISecondCPrimitiveKernel_zero_outside_compact hC D ε m q hnC, mul_zero]

end

end Erdos287.PairPrimeMoment
