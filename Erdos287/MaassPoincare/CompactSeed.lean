module

public import Erdos287.MaassPoincare.CuspInfinity
public import Erdos287.MaassPoincare.Continuity
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups ContDiff

noncomputable section

/-- A fixed smooth positive-height bump, equal to one near height 2. -/
def heightBump : ContDiffBump (2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The concrete compactly supported smooth height seed. -/
def compactSeed (y : ℝ) : ℂ := heightBump y

lemma compactSeed_contDiff : ContDiff ℝ ∞ compactSeed :=
  Complex.ofRealCLM.contDiff.comp heightBump.contDiff

lemma compactSeed_continuous : Continuous compactSeed := compactSeed_contDiff.continuous

lemma compactSeed_support {y : ℝ} (hy : compactSeed y ≠ 0) : 3 / 2 ≤ y ∧ y ≤ 5 / 2 := by
  have hy' : heightBump y ≠ 0 := by simpa only [compactSeed, ne_eq, Complex.ofReal_eq_zero] using hy
  have hm : y ∈ Function.support heightBump := hy'
  rw [ContDiffBump.support_eq] at hm
  have hh : |y - 2| < 1 / 2 := by simpa only [heightBump, Metric.mem_ball, Real.dist_eq] using hm
  rcases abs_lt.mp hh with ⟨hlo, hhi⟩
  constructor <;> linarith

lemma compactSeed_hasCompactSupport : HasCompactSupport compactSeed := by
  apply HasCompactSupport.intro (K := Set.Icc (3 / 2 : ℝ) (5 / 2)) isCompact_Icc
  intro y hy
  by_contra hne
  exact hy (compactSeed_support hne)

@[simp] lemma compactSeed_two : compactSeed 2 = 1 := by
  change (heightBump 2 : ℂ) = 1
  have hh : heightBump 2 = 1 := heightBump.one_of_mem_closedBall (by simp [heightBump])
  rw [hh, Complex.ofReal_one]

/-- The fixed seed produces an actual continuous automorphic Poincaré series at every level. -/
lemma compact_series_continuous {N : ℕ} (hN : 0 < N) (n : ℤ) :
    Continuous (series N n compactSeed) :=
  series_continuous hN n compactSeed_continuous (by norm_num : (0 : ℝ) < 3 / 2)
    (fun _ hy => (compactSeed_support hy).1)

/-- The fixed smooth compact seed gives a nonzero Poincaré series at every positive level. -/
lemma compact_series_ne_zero {N : ℕ} (hN : 0 < N) (n : ℤ) :
    series N n compactSeed ≠ 0 := by
  let z : UpperHalfPlane := ⟨⟨0, 2⟩, by norm_num⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hhigh : 1 < (3 / 2 : ℝ) * ((N : ℝ) ^ 2 * z.im) := by
    change 1 < (3 / 2 : ℝ) * ((N : ℝ) ^ 2 * 2)
    nlinarith
  have hz := series_eq_seed_of_high hN n compactSeed (by norm_num : (0 : ℝ) < 3 / 2)
    (fun _ hy => (compactSeed_support hy).1) z hhigh
  have hvalue : series N n compactSeed z = 1 := by
    rw [hz]
    simp [seed, z]
  intro he
  have hh := congrFun he z
  rw [hvalue] at hh
  norm_num at hh

end

end Erdos287.MaassPoincare
