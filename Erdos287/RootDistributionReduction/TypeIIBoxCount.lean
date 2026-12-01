import Erdos287.RootDistributionReduction.HBBoxLengths
import Erdos287.RootDistributionReduction.TypeIIDeletionBudget
import Erdos287.FactorableUpper.FiniteFamily

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset FactorableUpper

abbrev HBDispersionBoxIndex := Σ j : ℕ, Σ block : ℕ,
  Σ _box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ, ℕ × ℕ × ℕ

/-- All four HB orders, original dyadic blocks, individual factor boxes,
and the independent long/inner/short product-box indices. -/
def hbDispersionBoxIndices (B : ℕ) : Finset HBDispersionBoxIndex := by
  classical
  let L := Nat.log 2 B + 1
  exact (Icc 1 4).sigma fun j ↦ (range L).sigma fun block ↦
    (factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B).sigma fun _ ↦
      range L ×ˢ (range L ×ˢ range L)

theorem hbDispersionBoxIndices_card (B : ℕ) :
    (hbDispersionBoxIndices B).card ≤ 4 * (Nat.log 2 B + 1) ^ 12 := by
  classical
  let L := Nat.log 2 B + 1
  have hL : 0 < L := by dsimp [L]; omega
  have hcard : (Icc (1 : ℕ) 4).card = 4 := by decide
  change ((Icc 1 4).sigma fun j ↦ (range L).sigma fun block ↦
    (factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B).sigma fun _ ↦
      range L ×ˢ (range L ×ˢ range L)).card ≤ _
  simp only [card_sigma, card_product, card_range, sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ j ∈ Icc 1 4, ∑ _block ∈ range L, L ^ 11 := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro block hblock
      have hbound : (factorBoxVectors (HeathBrown.factors (dyadicHBCutoff block) j).length B).card ≤ L ^ 8 := by
        rw [factorBoxVectors_card, HeathBrown.factors_length _ (mem_Icc.mp hj).1]
        exact Nat.pow_le_pow_right hL (by have := (mem_Icc.mp hj).2; omega)
      calc
        _ ≤ L ^ 8 * (L * (L * L)) := Nat.mul_le_mul_right _ hbound
        _ = L ^ 11 := by ring
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_range, hcard]
      dsimp [L]
      ring


theorem factorBoxVectors_mono {r B C : ℕ} (hBC : B ≤ C) : factorBoxVectors r B ⊆ factorBoxVectors r C := by
  classical
  intro box hbox
  have hlog := Nat.log_mono_right (b := 2) hBC
  simp only [factorBoxVectors, Fintype.mem_piFinset] at hbox ⊢
  intro i
  exact mem_range.mpr ((mem_range.mp (hbox i)).trans_le (Nat.add_le_add_right hlog 1))

theorem dyadic_box_index_le {B b short : ℕ} (hs : short ∈ Ico (2 ^ b) (2 ^ (b + 1))) (hB : short ≤ B) :
    b ≤ Nat.log 2 B := by
  have heq := Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hs).1 (mem_Ico.mp hs).2
  rw [← heq]
  exact Nat.log_mono_right hB

theorem actual_hbDispersionBoxIndices_mem {S : Finset ℕ} {B j block c a b : ℕ}
    (hSB : S.sup id ≤ B) (hj : j ∈ Icc 1 4) (hblock : block ∈ dyadicSlices S)
    {box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ}
    (hbox : box ∈ activeFactorBoxes S block j)
    (hc : c ∈ range (Nat.log 2 (S.sup id) + 1)) (ha : a ∈ range (Nat.log 2 (S.sup id) + 1))
    (hb : b ≤ Nat.log 2 B) : (⟨j, block, box, c, a, b⟩ : HBDispersionBoxIndex) ∈ hbDispersionBoxIndices B := by
  classical
  have hlog := Nat.log_mono_right (b := 2) hSB
  have hblockrange : block ∈ range (Nat.log 2 B + 1) := by
    obtain ⟨m, hm, heq⟩ := mem_image.mp hblock
    have hmB : m ≤ B := (Finset.le_sup (f := id) hm).trans hSB
    change Nat.log 2 m = block at heq
    rw [← heq]
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hmB))
  have hboxB := factorBoxVectors_mono hSB (mem_filter.mp hbox).1
  exact mem_sigma.mpr ⟨hj, mem_sigma.mpr ⟨hblockrange, mem_sigma.mpr ⟨hboxB,
    mem_product.mpr ⟨mem_range.mpr ((mem_range.mp hc).trans_le (Nat.add_le_add_right hlog 1)),
      mem_product.mpr ⟨mem_range.mpr ((mem_range.mp ha).trans_le (Nat.add_le_add_right hlog 1)),
        mem_range.mpr (Nat.lt_succ_of_le hb)⟩⟩⟩⟩⟩

attribute [local irreducible] sieveDimension M26

theorem dyadic_box_count_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {B T : ℕ}
    (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T) :
    (Nat.log 2 B + 1 : ℝ) ≤ 100 * Real.log N := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hpow := Nat.pow_log_le_self 2 hB.ne'
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 2 B))
    (by exact_mod_cast hpow : (2 : ℝ) ^ (Nat.log 2 B) ≤ B)
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogB := Real.log_le_log hB0 (show (B : ℝ) ≤ 2 * B by nlinarith only [hB0])
  have hbudget := hb_log_box_factor_M26 A hD hN i hB hTN hBT
  have hv := one_le_log_of_M26_quarter_le hN
  have hNat0 : (0 : ℝ) ≤ Nat.log 2 B := by positivity
  nlinarith only [hlog, hlog2, hlogB, hbudget, hv, hNat0]

theorem hbDispersionBoxIndices_card_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {B T : ℕ}
    (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T) :
    ((hbDispersionBoxIndices B).card : ℝ) ≤ (100 * Real.log N) ^ 13 := by
  have hcount := dyadic_box_count_M26 A hD hN i hB hTN hBT
  have hv := one_le_log_of_M26_quarter_le hN
  have hbase : 4 ≤ 100 * Real.log N := by linarith only [hv]
  calc
    _ ≤ 4 * (Nat.log 2 B + 1 : ℝ) ^ 12 := by exact_mod_cast hbDispersionBoxIndices_card B
    _ ≤ (100 * Real.log N) * (100 * Real.log N) ^ 12 := mul_le_mul hbase
      (pow_le_pow_left₀ (by positivity) hcount 12) (by positivity) (by positivity)
    _ = _ := by ring

set_option linter.constructorNameAsVariable false in
theorem actual_family_box_deletion_budget_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (i : Fin sieveDimension) {B T : ℕ} (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T) :
    1000 * (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖) *
      (hbDispersionBoxIndices B).card * (1 + Real.log (2 * (B : ℝ))) ^ 32 *
        Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) ≤
          Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 16) := by
  classical
  have hlevel := largeRosserLevel_bounds_M26 hN
  have hTV : (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖) ≤
      (100 * Real.log N) ^ (4 * 10 ^ 18) := by
    convert rosserFamilyCoefficient_l1_M26 hN hlevel.1 hlevel.2 using 1
    apply sum_congr (by ext t; simp)
    intro t ht
    rfl
  have hcount := hbDispersionBoxIndices_card_M26 A hD hN i hB hTN hBT
  have hv := one_le_log_of_M26_quarter_le hN
  have hnum : (1000 : ℝ) ≤ (100 * Real.log N) ^ 2 := by nlinarith only [hv, sq_nonneg (Real.log N - 1)]
  have htotal := mul_le_mul (mul_le_mul hnum hTV (sum_nonneg (fun _ _ ↦ norm_nonneg _)) (by positivity)) hcount
    (by positivity) (by positivity)
  have htotal' : 1000 * (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖) *
      (hbDispersionBoxIndices B).card ≤ (100 * Real.log N) ^ (4 * 10 ^ 18 + 15) := by
    convert htotal using 1
    rw [← pow_add, ← pow_add]
    congr 1
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htotal' (by positivity)) (by positivity)).trans
    (deletion_box_family_budget_M26 A hD hN i hB hTN hBT (by norm_num))

end

end Erdos287.PairPrimeMoment
