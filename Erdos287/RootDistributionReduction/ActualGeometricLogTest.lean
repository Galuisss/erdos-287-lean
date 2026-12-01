import Erdos287.RootDistributionReduction.GeometricDyadicScale
import Erdos287.RootDistributionReduction.CutoffArgumentWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Set
open scoped SchwartzMap FourierTransform ContDiff

attribute [local instance] lcmNeZero

theorem poissonDyadicY_int_window {h : ℤ} {b L : ℕ}
    (hh : h ≠ 0) (hb : b ≠ 0) (hL : L ≠ 0) :
    1 ≤ poissonDyadicY h.natAbs b L * (4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))| / L) ∧
      poissonDyadicY h.natAbs b L * (4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))| / L) ≤ 4 := by
  have hcast : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by simp
  have hh' : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
  simpa only [hcast, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ b from Nat.cast_nonneg b)] using
    poissonDyadicY_window hh' hb hL

def dyadicPoissonLogTest (r : ℕ) (M : ℝ) (h : ℤ) (b L : ℕ)
    (hh : h ≠ 0) (hb : b ≠ 0) (hL : L ≠ 0)
    (hx : 4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))| / L ≤ 1 / 1000000) :
    BesselTransform.LogTest (poissonDyadicY h.natAbs b L) :=
  poissonLogTest r (poissonDyadicY h.natAbs b L)
    (M / (4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))|))
    (M * h / (4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))|))
    (poissonDyadicY_large_of_small_argument
      (Int.natAbs_ne_zero.mpr hh) hb hL (by simpa [abs_mul] using hx))

theorem dyadicPoissonLogTest_physical (r : ℕ) (M : ℝ) (h : ℤ) (b L : ℕ)
    (hh : h ≠ 0) (hb : b ≠ 0) (hL : L ≠ 0)
    (hx : 4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))| / L ≤ 1 / 1000000) :
    (dyadicPoissonLogTest r M h b L hh hb hL hx).physical
      (4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))| / L) =
      ((M / L : ℝ) : ℂ) * 𝓕 (DICutoff.schwartzPhi r) (M * h / L) := by
  have hw := poissonDyadicY_int_window hh hb hL
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  apply poissonLogTest_trace_value r _ (abs_pos.mpr (mul_ne_zero hhR hbR))
    (by exact_mod_cast Nat.pos_of_ne_zero hL) hw.1
  have he : (4 : ℝ) ≤ Real.exp 2 := by
    have hh := Real.add_one_le_exp (1 : ℝ)
    have hs := mul_le_mul hh hh (by norm_num : (0 : ℝ) ≤ 1 + 1) (Real.exp_nonneg 1)
    rw [← Real.exp_add] at hs
    norm_num at hs ⊢
    exact hs
  exact hw.2.trans he

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem dyadicPoissonLogTest_ratios_M26 {N M : ℝ} (h : ℤ) (b L : ℕ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hh : h ≠ 0) (hb : b ≠ 0) (hL : L ≠ 0)
    (hf : |M * (h : ℝ) / L| ≤ N ^ (2 * DITail.omega)) :
    |M / (4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))|)| * Real.exp 3 /
        poissonDyadicY h.natAbs b L ≤ N ^ (3 * DITail.omega) ∧
    |M * h / (4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))|)| * Real.exp 3 /
        poissonDyadicY h.natAbs b L ≤ N ^ (3 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  let d := 4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))|
  let Y := poissonDyadicY h.natAbs b L
  have hd : 0 < d := by dsimp only [d]; positivity
  have hY : 0 < Y := by dsimp only [Y, poissonDyadicY, poissonBlockY]; positivity
  have hx : 0 < d / L := by positivity
  have hw : 1 ≤ Y * (d / L) := (poissonDyadicY_int_window hh hb hL).1
  have hid : |M * h / d| * (d / L) = |M * (h : ℝ) / L| := by
    rw [← abs_of_pos hx, ← abs_mul]
    congr 1
    field_simp
  have hm := mul_le_mul_of_nonneg_left hw (abs_nonneg (M * (h : ℝ) / d))
  have hbase : |M * h / d| / Y ≤ |M * (h : ℝ) / L| := by
    apply (div_le_iff₀ hY).mpr
    rw [← hid]
    nlinarith only [hm]
  have he : Real.exp 3 ≤ N ^ DITail.omega := exp_three_le_twenty_seven.trans
    ((by norm_num : (27 : ℝ) ≤ 10 ^ 200).trans (fixed_large_log_derivative_constant_M26 hN))
  have ha : |M * h / d| * Real.exp 3 / Y ≤ N ^ (3 * DITail.omega) := by
    calc
      _ = Real.exp 3 * (|M * h / d| / Y) := by ring
      _ ≤ N ^ DITail.omega * N ^ (2 * DITail.omega) :=
        mul_le_mul he (hbase.trans hf) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hhNat : 1 ≤ h.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hh)
  have hh1 : (1 : ℝ) ≤ |(h : ℝ)| := by
    have hhR : (1 : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast hhNat
    simpa using hhR
  have hA : |M / d| ≤ |M * h / d| := by
    have hh' := mul_le_mul_of_nonneg_left hh1 (abs_nonneg (M / d))
    have hid' : |M * h / d| = |M / d| * |(h : ℝ)| := by rw [← abs_mul]; congr 1; ring
    rw [hid']
    simpa only [mul_one] using hh'
  exact ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Real.exp_nonneg 3)) hY.le).trans ha, ha⟩

theorem dyadicPoissonLogTest_derivativeBudget_M26 {N M : ℝ} (h : ℤ) (b L : ℕ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hh : h ≠ 0) (hb : b ≠ 0) (hL : L ≠ 0)
    (hx : 4 * Real.pi * Real.sqrt |((h : ℝ) * (b : ℝ))| / L ≤ 1 / 1000000)
    (hf : |M * (h : ℝ) / L| ≤ N ^ (2 * DITail.omega)) :
    BesselTransform.derivativeBudget (dyadicPoissonLogTest DICutoff.order M h b L hh hb hL hx) ≤
      N ^ (25 * DITail.omega) := by
  have hr := dyadicPoissonLogTest_ratios_M26 h b L hN hh hb hL hf
  exact poissonLogTest_derivativeBudget_M26 hN _ hr.1 hr.2

/-- Every actual nonzero completed cell has the required source support scale. -/
theorem completed_trace_argument_strong_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊)
    (m₁ : ZMod q₁) (m₂ : ZMod q₂) :
    4 * Real.pi * Real.sqrt |((h : ℝ) * (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ℝ))| /
      (Nat.lcm q₁ q₂ : ℝ) ≤ 1 / 1000000 :=
  trace_argument_strong_of_height (by exact_mod_cast NeZero.pos (Nat.lcm q₁ q₂))
    (finite_root_frequency_abs_le (pos_of_M26_quarter_le hN) q₁ q₂ hh)
    (completedRootPairReducedFrequency_nonneg _ _ _ _ _ _)
    (by exact_mod_cast (completedRootPairReducedFrequency_lt q₁ q₂ c₁ c₂ m₁ m₂).le)
    (doubleRootHeight_trace_strong_budget_M26 hN q₁ q₂ hM hL)

def completedPoissonLogTest {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊) (hne : h ≠ 0)
    (m₁ : ZMod q₁) (m₂ : ZMod q₂)
    (hb : 0 < completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂) :
    BesselTransform.LogTest (poissonDyadicY h.natAbs
      (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂).toNat (Nat.lcm q₁ q₂)) :=
  dyadicPoissonLogTest DICutoff.order M h
    (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂).toNat (Nat.lcm q₁ q₂) hne
    (Nat.ne_zero_of_lt (Int.pos_iff_toNat_pos.mp hb)) (NeZero.ne _) (by
      have he : ((completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂).toNat : ℝ) =
          (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hb.le
      rw [he]
      exact completed_trace_argument_strong_M26 hN q₁ q₂ c₁ c₂ hM hL hh m₁ m₂)

theorem completedPoissonLogTest_physical {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊) (hne : h ≠ 0)
    (m₁ : ZMod q₁) (m₂ : ZMod q₂)
    (hb : 0 < completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂) :
    (completedPoissonLogTest hN q₁ q₂ c₁ c₂ hM hL hh hne m₁ m₂ hb).physical
      (4 * Real.pi * Real.sqrt |((h : ℝ) * (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ℝ))| /
        (Nat.lcm q₁ q₂ : ℝ)) =
      ((M / (Nat.lcm q₁ q₂ : ℝ) : ℝ) : ℂ) *
        𝓕 (DICutoff.schwartzPhi DICutoff.order) (M * h / (Nat.lcm q₁ q₂ : ℝ)) := by
  have he : ((completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂).toNat : ℝ) =
      (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hb.le
  rw [← he]
  unfold completedPoissonLogTest
  exact dyadicPoissonLogTest_physical DICutoff.order M h
    (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂).toNat (Nat.lcm q₁ q₂) _ _ _ _

theorem completedPoissonLogTest_derivativeBudget_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊) (hne : h ≠ 0)
    (m₁ : ZMod q₁) (m₂ : ZMod q₂)
    (hb : 0 < completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂)
    (hf : rootSmallArgument N M q₁ q₂ h) :
    BesselTransform.derivativeBudget
      (completedPoissonLogTest hN q₁ q₂ c₁ c₂ hM hL hh hne m₁ m₂ hb) ≤ N ^ (25 * DITail.omega) := by
  unfold completedPoissonLogTest
  apply dyadicPoissonLogTest_derivativeBudget_M26 h
    (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂).toNat (Nat.lcm q₁ q₂) hN
  simpa only [rootSmallArgument, mul_div_assoc, div_mul_eq_mul_div] using hf

theorem completedPoissonLogTest_mellinTwist_budget_M26 {N M : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hM : N ^ (1 / 10 : ℝ) ≤ M) (hL : N ^ (1 / 10 : ℝ) ≤ (Nat.lcm q₁ q₂ : ℝ))
    {h : ℤ} (hh : h ∈ DIPoisson.finiteFrequencies ⌊doubleRootHeight N M q₁ q₂⌋₊) (hne : h ≠ 0)
    (m₁ : ZMod q₁) (m₂ : ZMod q₂)
    (hb : 0 < completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂)
    (hf : rootSmallArgument N M q₁ q₂ h) (t : ℝ) :
    BesselTransform.derivativeBudget
      ((completedPoissonLogTest hN q₁ q₂ c₁ c₂ hM hL hh hne m₁ m₂ hb).mellinTwist t) ≤
        N ^ (26 * DITail.omega) * (1 + |t|) ^ 6 := by
  have hr := dyadicPoissonLogTest_ratios_M26 h
    (completedRootPairReducedFrequency q₁ q₂ c₁ c₂ m₁ m₂).toNat (Nat.lcm q₁ q₂) hN hne
    (Nat.ne_zero_of_lt (Int.pos_iff_toNat_pos.mp hb)) (NeZero.ne _)
    (by simpa only [rootSmallArgument, mul_div_assoc, div_mul_eq_mul_div] using hf)
  unfold completedPoissonLogTest dyadicPoissonLogTest
  exact poissonLogTest_mellinTwist_budget_M26 hN _ hr.1 hr.2 t

end

end Erdos287.PairPrimeMoment
