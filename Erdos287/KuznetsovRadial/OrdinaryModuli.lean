import Erdos287.DoubleHeight.WatsonModuli

/-! One actual finite set of ordinary moduli supports every Watson physical cutoff. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set MaassPoincare DoubleHeight
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def ordinaryPhysicalArgument {N : ℕ} (n m : ℤ) (q : Modulus N) : ℝ :=
  4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q.val

lemma ordinaryPhysicalArgument_pos {N : ℕ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (q : Modulus N) : 0 < ordinaryPhysicalArgument n m q := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hn0 hm0)))
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q.val))

def ordinaryPhysicalModuli (N : ℕ) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {l : ℝ} (hl : 0 < l) : Finset (Modulus N) :=
  activeModuliFinset N (physicalHeight_pos hn hl) (physicalHeight_pos hm hl)

lemma mem_ordinaryPhysicalModuli_iff {N : ℕ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {l : ℝ} (hl : 0 < l) (q : Modulus N) :
    q ∈ ordinaryPhysicalModuli N hn hm hl ↔ l ≤ ordinaryPhysicalArgument n m q := by
  have hn0 : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hm0 : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hq : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have ht := ordinaryPhysicalArgument_pos hn hm q
  have hs := Real.sq_sqrt (mul_pos hn0 hm0).le
  have he : (physicalHeight n l * physicalHeight m l * (q.val : ℝ) ^ 2) *
      ordinaryPhysicalArgument n m q ^ 2 = l ^ 2 := by
    unfold physicalHeight ordinaryPhysicalArgument
    field_simp
    nlinarith
  simp only [ordinaryPhysicalModuli, activeModuliFinset, Set.Finite.mem_toFinset, activeModuli, Set.mem_setOf_eq]
  rw [← (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)), he, one_mul, sq_le_sq₀ hl.le ht.le]

lemma ordinaryPhysicalModuli_subset_tensor {N : ℕ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {l A : ℝ} (hl : 0 < l) (hA : Real.exp A ≤ l / 2) :
    ordinaryPhysicalModuli N hn hm hl ⊆
      activeModuliFinset N (tensorHeight_pos n hn A) (tensorHeight_pos m hm A) := by
  intro q hq
  simp only [activeModuliFinset, Set.Finite.mem_toFinset, activeModuli, Set.mem_setOf_eq]
  have hq' : physicalHeight n l * physicalHeight m l * (q.val : ℝ) ^ 2 ≤ 1 := by
    simpa only [ordinaryPhysicalModuli, activeModuliFinset, Set.Finite.mem_toFinset,
      activeModuli, Set.mem_setOf_eq] using hq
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

end Erdos287.KuznetsovRadial
