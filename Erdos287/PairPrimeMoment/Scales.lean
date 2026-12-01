import Erdos287.SinglePrimeMoment
import Erdos287.LinearSieve.FiniteTwoStage
import Erdos287.Selberg.PrimeSieve
import Erdos287.ConcreteSieve.PairReduction

namespace Erdos287.PairPrimeMoment

noncomputable section

open Real SinglePrimeMoment

def middleScale (N : ℝ) : ℝ := N ^ (1 / (10 : ℝ) ^ 18)

def primeCutoff (N : ℝ) : ℕ := ⌈N ^ (1 / 4 : ℝ)⌉₊

def lastSiftingPrime (N : ℝ) : ℕ := primeCutoff N - 1

def siftingPrimes (N : ℝ) : Finset ℕ :=
  (Finset.Ioc (rhoPrimeCutoff N) (lastSiftingPrime N)).filter Nat.Prime

def smallStagePrimes (N : ℝ) : Finset ℕ := (siftingPrimes N).filter (fun p ↦ (p : ℝ) < middleScale N)

def largeStagePrimes (N : ℝ) : Finset ℕ := (siftingPrimes N).filter (fun p ↦ middleScale N ≤ p)

theorem smallStagePrimes_prime {N : ℝ} {p : ℕ} (hp : p ∈ smallStagePrimes N) : p.Prime :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

theorem largeStagePrimes_prime {N : ℝ} {p : ℕ} (hp : p ∈ largeStagePrimes N) : p.Prime :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

theorem smallStagePrimes_le_smallSieveCutoff {N : ℝ} {p : ℕ} (hp : p ∈ smallStagePrimes N) :
    p ≤ Mertens.smallSieveCutoff N :=
  Nat.le_floor ((Finset.mem_filter.mp hp).2.le)

theorem largeStagePrimes_middle_le {N : ℝ} {p : ℕ} (hp : p ∈ largeStagePrimes N) : middleScale N ≤ p :=
  (Finset.mem_filter.mp hp).2

theorem mem_siftingPrimes {N : ℝ} {p : ℕ} :
    p ∈ siftingPrimes N ↔ rhoPrimeCutoff N < p ∧ p < primeCutoff N ∧ p.Prime := by
  simp only [siftingPrimes, Finset.mem_filter, Finset.mem_Ioc, lastSiftingPrime]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hp0 := hp.pos
    exact ⟨h1, by omega, hp⟩
  · rintro ⟨h1, h2, hp⟩
    exact ⟨⟨h1, by omega⟩, hp⟩

theorem stage_primeProduct_split (N : ℝ) :
    (∏ p ∈ smallStagePrimes N, (1 - 1 / ((p : ℝ) - 1))) *
      (∏ p ∈ largeStagePrimes N, (1 - 1 / ((p : ℝ) - 1))) =
        Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) := by
  unfold smallStagePrimes largeStagePrimes Mertens.sieveIntervalProduct
  have heq : (siftingPrimes N).filter (fun p : ℕ ↦ middleScale N ≤ (p : ℝ)) =
      (siftingPrimes N).filter (fun p : ℕ ↦ ¬(p : ℝ) < middleScale N) := by
    ext p
    simp only [Finset.mem_filter, not_lt]
  rw [heq, Finset.prod_filter_mul_prod_filter_not]
  rfl

private theorem cubic_root_small {v : ℝ} (hv : (10 : ℝ) ^ 60 ≤ v) :
    (10 : ℝ) ^ 20 ≤ v ^ (1 / 3 : ℝ) ∧ v ^ (1 / 3 : ℝ) < v / (10 : ℝ) ^ 18 := by
  have hv0 : 0 < v := (by norm_num : (0 : ℝ) < 10 ^ 60).trans_le hv
  let H := v ^ (1 / 3 : ℝ)
  have hH : 0 ≤ H := Real.rpow_nonneg hv0.le _
  have hc : H ^ 3 = v := by dsimp [H]; rw [← Real.rpow_mul_natCast hv0.le]; norm_num
  have hbase : ((10 : ℝ) ^ 20) ^ 3 ≤ H ^ 3 := by rw [hc]; norm_num at hv ⊢; exact hv
  have hlarge : (10 : ℝ) ^ 20 ≤ H := (pow_le_pow_iff_left₀ (by positivity) hH (by decide : (3 : ℕ) ≠ 0)).mp hbase
  refine ⟨hlarge, (lt_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 18)).mpr ?_⟩
  change H * (10 : ℝ) ^ 18 < v
  have hH0 : 0 < H := (by norm_num : (0 : ℝ) < 10 ^ 20).trans_le hlarge
  have hsq : (10 : ℝ) ^ 18 < H ^ 2 := by nlinarith [sq_nonneg (H - 10 ^ 20)]
  have hm := mul_lt_mul_of_pos_left hsq hH0
  nlinarith only [hm, hc]

attribute [local irreducible] sieveDimension M26

theorem log_scale_lower_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 60 ≤ Real.log N :=
  (by norm_num : (10 : ℝ) ^ 60 ≤ 2 ^ 200).trans
    (two_pow_le_log_of_M26_quarter_le (e := 200) (by have := threshold_exponent_ge_1024; omega) hN)

theorem rhoPrimeCutoff_large_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    10 ^ 12 ≤ rhoPrimeCutoff N ∧ (rhoPrimeCutoff N : ℝ) < middleScale N := by
  have hN0 := pos_of_M26_quarter_le hN
  obtain ⟨hH, hHsmall⟩ := cubic_root_small (log_scale_lower_M26 hN)
  constructor
  · apply Nat.le_floor
    have hex := Real.add_one_le_exp ((Real.log N) ^ (1 / 3 : ℝ))
    norm_num
    linarith
  · apply (Nat.floor_le (Real.exp_pos _).le).trans_lt
    have he := Real.exp_lt_exp.mpr hHsmall
    simpa only [middleScale, Real.rpow_def_of_pos hN0, div_eq_mul_inv, mul_comm, one_mul] using he

theorem lastSiftingPrime_log_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    0 < lastSiftingPrime N ∧ Real.log N / 4 - 1 ≤ Real.log (lastSiftingPrime N : ℝ) ∧
      Real.log (lastSiftingPrime N : ℝ) ≤ Real.log N / 4 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := log_scale_lower_M26 hN
  let z := N ^ (1 / 4 : ℝ)
  have hz0 : 0 < z := Real.rpow_pos_of_pos hN0 _
  have hzlog : Real.log z = Real.log N / 4 := by dsimp [z]; rw [Real.log_rpow hN0]; ring
  have hz2 : 2 ≤ z := by have hh := Real.log_le_sub_one_of_pos hz0; rw [hzlog] at hh; nlinarith only [hv, hh]
  have hzceil : z ≤ (primeCutoff N : ℝ) := Nat.le_ceil z
  have hZ : 1 ≤ primeCutoff N := by exact_mod_cast (show (1 : ℝ) ≤ primeCutoff N by linarith)
  have hlast : (lastSiftingPrime N : ℝ) = (primeCutoff N : ℝ) - 1 := by
    unfold lastSiftingPrime
    simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hZ
  have hlow : z - 1 ≤ (lastSiftingPrime N : ℝ) := by rw [hlast]; linarith only [hzceil]
  have hhi : (lastSiftingPrime N : ℝ) < z := by
    have hh := Nat.ceil_lt_add_one hz0.le
    change (primeCutoff N : ℝ) < z + 1 at hh
    rw [hlast]
    linarith
  have hq0 : (0 : ℝ) < lastSiftingPrime N := by linarith
  refine ⟨by exact_mod_cast hq0, ?_, ?_⟩
  · have hh := Real.log_le_log hz0 (show z ≤ 2 * (lastSiftingPrime N : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hq0.ne', hzlog] at hh
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · exact (Real.log_le_log hq0 hhi.le).trans_eq hzlog

theorem rhoPrimeCutoff_le_last_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    rhoPrimeCutoff N ≤ lastSiftingPrime N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv0 := Real.log_pos (one_lt_of_M26_quarter_le hN)
  have hy := (rhoPrimeCutoff_large_M26 hN).2
  have hwz : middleScale N < N ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (one_lt_of_M26_quarter_le hN) (by norm_num)
  have hlt : rhoPrimeCutoff N < primeCutoff N := Nat.lt_ceil.mpr (hy.trans hwz)
  unfold lastSiftingPrime
  omega

theorem smallStagePrimes_odd_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {p : ℕ} (hp : p ∈ smallStagePrimes N) : 3 ≤ p := by
  have hy := (rhoPrimeCutoff_bounds_M26 hN).1
  have hm := mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1
  omega

theorem largeStagePrimes_odd_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {p : ℕ} (hp : p ∈ largeStagePrimes N) : 2 < p := by
  have hy := (rhoPrimeCutoff_bounds_M26 hN).1
  have hm := mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1
  omega

end

end Erdos287.PairPrimeMoment
