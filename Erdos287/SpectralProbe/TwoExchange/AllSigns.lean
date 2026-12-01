import Erdos287.SpectralProbe.TwoExchange.Positive
import Erdos287.SpectralProbe.TwoExchange.SignTransport

/-! The two-exchange bound for the original signed integer Fourier carrier. -/

namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

open SingleExchange ExchangeBudget

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem two_exchange_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L ^ (375 / 512 : ℝ)) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnPlo : ∀ n ∈ I, P ≤ (n.natAbs : ℝ))
    (hnPhi : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (T : ℝ), 1 / 4 ≤ T → RadialGap N.pos T I hn0) :
    exceptionalRealMean L U (L ^ (31 / 16 : ℝ) / P) I a hn0 ≤
      Real.exp 4000000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by
  classical
  let Ipos := I.filter (fun n => 0 < n)
  let Ineg := I.filter (fun n => ¬0 < n)
  let hnpos : ∀ n ∈ Ipos, n ≠ 0 := fun n hn => hn0 n (Finset.mem_filter.mp hn).1
  let hnneg : ∀ n ∈ Ineg, n ≠ 0 := fun n hn => hn0 n (Finset.mem_filter.mp hn).1
  have hpositive : ∀ n ∈ Ipos, 0 < n := fun n hn => (Finset.mem_filter.mp hn).2
  have hnegative : ∀ n ∈ Ineg, n < 0 := by
    intro n hn
    have hnp := (Finset.mem_filter.mp hn).2
    have hnz := hnneg n hn
    omega
  have hposlo : ∀ n ∈ Ipos, P ≤ (n : ℝ) := by
    intro n hn
    have he : (n.natAbs : ℝ) = (n : ℝ) := by rw [Nat.cast_natAbs, abs_of_pos (hpositive n hn)]
    exact (hnPlo n (Finset.mem_filter.mp hn).1).trans_eq he
  have hposhi : ∀ n ∈ Ipos, (n : ℝ) ≤ 2 * P := by
    intro n hn
    have he : (n.natAbs : ℝ) = (n : ℝ) := by rw [Nat.cast_natAbs, abs_of_pos (hpositive n hn)]
    exact he.symm.trans_le (hnPhi n (Finset.mem_filter.mp hn).1)
  have hpos := positive_two_exchange_bound hL hP hPL U hU Ipos a hnpos hpositive hposlo hposhi
    (fun N T hT => radialGap_mono N.pos T hn0 hnpos (Finset.filter_subset _ _) (hgap N T hT))
  let J := Ineg.image (fun n => -n)
  let b : ℤ → ℂ := fun n => star (a (-n))
  let hnJ := Conjugation.negate_nonzero Ineg hnneg
  have hJpos : ∀ n ∈ J, 0 < n := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact neg_pos.mpr (hnegative m hm)
  have hJlo : ∀ n ∈ J, P ≤ (n : ℝ) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have he : (m.natAbs : ℝ) = ((-m : ℤ) : ℝ) := by
      have hh : ((-m).natAbs : ℝ) = ((-m : ℤ) : ℝ) := by
        rw [Nat.cast_natAbs, abs_of_pos (neg_pos.mpr (hnegative m hm))]
      simpa only [Int.natAbs_neg] using hh
    exact (hnPlo m (Finset.mem_filter.mp hm).1).trans_eq he
  have hJhi : ∀ n ∈ J, (n : ℝ) ≤ 2 * P := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have he : (m.natAbs : ℝ) = ((-m : ℤ) : ℝ) := by
      have hh : ((-m).natAbs : ℝ) = ((-m : ℤ) : ℝ) := by
        rw [Nat.cast_natAbs, abs_of_pos (neg_pos.mpr (hnegative m hm))]
      simpa only [Int.natAbs_neg] using hh
    exact he.symm.trans_le (hnPhi m (Finset.mem_filter.mp hm).1)
  have hneg := positive_two_exchange_bound hL hP hPL U hU J b hnJ hJpos hJlo hJhi
    (fun N T hT => radialGap_negate N.pos T Ineg hnneg
      (radialGap_mono N.pos T hn0 hnneg (Finset.filter_subset _ _) (hgap N T hT)))
  change exceptionalRealMean L U (L ^ (31 / 16 : ℝ) / P)
    (Ineg.image (fun n => -n)) (fun n => star (a (-n))) (Conjugation.negate_nonzero Ineg hnneg) ≤ _ at hneg
  rw [← Conjugation.exceptionalRealMean_negate L U (L ^ (31 / 16 : ℝ) / P) Ineg a hnneg] at hneg
  change _ ≤ Real.exp 2300000 * (1 + Real.log (2 * L)) ^ 2 * L *
    coefficientMass (Ineg.image (fun n => -n)) (fun n => star (a (-n))) at hneg
  rw [negate_coefficientMass] at hneg
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 : 0 < L ^ (31 / 16 : ℝ) / P := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
  have hsplit := exceptionalRealMean_partition_le L U hU _ hY0 I a hn0 (fun n => 0 < n)
  have hmass : coefficientMass Ipos a + coefficientMass Ineg a = coefficientMass I a :=
    coefficientMass_filter_partition I a (fun n => 0 < n)
  have hconstant : (2 : ℝ) * Real.exp 2300000 ≤ Real.exp 4000000 := by
    have hh : (2 : ℝ) ≤ Real.exp 1700000 := by linarith [Real.add_one_le_exp 1700000]
    calc
      _ ≤ Real.exp 1700000 * Real.exp 2300000 := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  calc
    _ ≤ 2 * exceptionalRealMean L U (L ^ (31 / 16 : ℝ) / P) Ipos a hnpos +
        2 * exceptionalRealMean L U (L ^ (31 / 16 : ℝ) / P) Ineg a hnneg := hsplit
    _ ≤ 2 * (Real.exp 2300000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass Ipos a) +
        2 * (Real.exp 2300000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass Ineg a) :=
      add_le_add (mul_le_mul_of_nonneg_left hpos (by norm_num))
        (mul_le_mul_of_nonneg_left hneg (by norm_num))
    _ = (2 * Real.exp 2300000) * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by
      rw [← hmass]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconstant (sq_nonneg _)) hL0.le)
      (coefficientMass_nonneg I a)

end
end Erdos287.SpectralProbe.TwoExchange
