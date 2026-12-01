import Erdos287.DoubleHeight.MixedTrace
import Erdos287.DoubleHeight.WatsonGeometry

/-! A fixed finite set of genuine mixed moduli supports every physical cutoff. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial MaassPoincare
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def physicalHeight (n : ℤ) (l : ℝ) : ℝ := l / (4 * Real.pi * (n.natAbs : ℝ))

lemma physicalHeight_pos {n : ℤ} (hn : n ≠ 0) {l : ℝ} (hl : 0 < l) : 0 < physicalHeight n l := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  exact div_pos hl (by positivity)

def mixedPhysicalArgument {u v : ℕ} (n m : ℤ) (q : MixedModulus u v) : ℝ :=
  4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / mixedRealModulus q

lemma mixedPhysicalArgument_pos {u v : ℕ} (hu : 0 < u) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (q : MixedModulus u v) : 0 < mixedPhysicalArgument n m q := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hn0 hm0)))
    (lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le hu q))

def mixedPhysicalModuli {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {l : ℝ} (hl : 0 < l) : Finset (MixedModulus u v) :=
  mixedActiveModuliFinset hu hv (physicalHeight_pos hn hl) (physicalHeight_pos hm hl)

lemma mem_mixedPhysicalModuli_iff {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (q : MixedModulus u v) :
    q ∈ mixedPhysicalModuli hu hv hn hm hl ↔ l ≤ mixedPhysicalArgument n m q := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hR : mixedRealModulus q ≠ 0 := mixedRealModulus_ne_zero hu q
  have ht : 0 < mixedPhysicalArgument n m q := mixedPhysicalArgument_pos hu hn hm q
  have hs := Real.sq_sqrt (mul_pos hn0 hm0).le
  have he : (physicalHeight n l * physicalHeight m l * mixedRealModulus q ^ 2) *
      mixedPhysicalArgument n m q ^ 2 = l ^ 2 := by
    unfold physicalHeight mixedPhysicalArgument
    field_simp
    nlinarith
  simp only [mixedPhysicalModuli, mixedActiveModuliFinset, Set.Finite.mem_toFinset,
    mixedActiveModuli, Set.mem_setOf_eq]
  rw [← (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)), he, one_mul, sq_le_sq₀ hl.le ht.le]

lemma cutoffPhysicalAverage_zero_of_small {φ : ℝ → ℂ} {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (D : ℝ) {x : ℝ} (hx : x < l) :
    cutoffPhysicalAverage φ D x = 0 := by
  have hz (s : ℝ) : dilateDITest φ (s / D) x = 0 := by
    by_contra hh
    have hs := (dilateDITest_support hcut (s / D) x hh).1
    have hle : l ≤ l * inverseWatsonRoot (s / D) :=
      le_mul_of_one_le_right hl.le (inverseWatsonRoot_ge_one _)
    linarith
  simp only [cutoffPhysicalAverage, hz, mul_zero, integral_zero]

lemma mixedPhysicalModuli_subset_tensor {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l A : ℝ} (hl : 0 < l) (hA : Real.exp A ≤ l / 2) :
    mixedPhysicalModuli hu hv hn hm hl ⊆
      mixedActiveModuliFinset hu hv (tensorHeight_pos n hn A) (tensorHeight_pos m hm A) := by
  intro q hq
  simp only [mixedActiveModuliFinset, Set.Finite.mem_toFinset, mixedActiveModuli, Set.mem_setOf_eq]
  have hq' : physicalHeight n l * physicalHeight m l * mixedRealModulus q ^ 2 ≤ 1 := by
    simpa only [mixedPhysicalModuli, mixedActiveModuliFinset, Set.Finite.mem_toFinset,
      mixedActiveModuli, Set.mem_setOf_eq] using hq
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hbn : tensorHeight n A ≤ physicalHeight n l := by
    calc
      _ ≤ ((l / 2) / (2 * Real.pi)) / (n.natAbs : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) hn0.le
      _ = _ := by unfold physicalHeight; field_simp; norm_num
  have hbm : tensorHeight m A ≤ physicalHeight m l := by
    calc
      _ ≤ ((l / 2) / (2 * Real.pi)) / (m.natAbs : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) hm0.le
      _ = _ := by unfold physicalHeight; field_simp; norm_num
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hbn hbm (tensorHeight_pos m hm A).le (physicalHeight_pos hn hl).le)
    (sq_nonneg _)).trans hq'

end
end Erdos287.DoubleHeight
