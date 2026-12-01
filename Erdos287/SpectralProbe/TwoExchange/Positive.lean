import Erdos287.SpectralProbe.SingleExchange.Final
import Erdos287.SpectralProbe.TwoExchange.WindowTransport
import Erdos287.SpectralProbe.ExceptionalFirstFallback

/-! Two genuine modulus exchanges for positive Fourier columns. -/

namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

open SingleExchange ExchangeBudget

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem positive_first_exchange_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L ^ (25 / 32 : ℝ)) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hn : ∀ n ∈ I, 0 < n) (hnPlo : ∀ n ∈ I, P ≤ (n : ℝ))
    (hnPhi : ∀ n ∈ I, (n : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (T : ℝ), 1 / 4 ≤ T → RadialGap N.pos T I hn0) :
    exceptionalRealMean L U (L ^ (57 / 32 : ℝ) / P) I a hn0 ≤
      Real.exp 1100000 * (1 + Real.log (2 * L)) * L * coefficientMass I a := by
  obtain ⟨hC, hY, hratio, hbase, hlog⟩ := first_exchange_parameters hL hP hPL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have habs : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P := by
    intro n hnI
    have he : (n.natAbs : ℝ) = (n : ℝ) := by rw [Nat.cast_natAbs, abs_of_pos (hn n hnI)]
    rw [he]
    exact hnPhi n hnI
  have hone := positive_once_exchange_bound hL hP hY (by simpa only [hratio] using hC)
    U hU I a hn hnPlo hnPhi hgap
  rw [hratio] at hone
  have hf := exceptional_first_exchange_fallback hL hP0 hPL U hU I a hn0 habs
  have hlog0 : 0 ≤ 1 + Real.log (2 * (L ^ (57 / 32 : ℝ) / P)) := by
    have hh := Real.log_nonneg (show 1 ≤ 2 * (L ^ (57 / 32 : ℝ) / P) by linarith)
    linarith
  apply hone.trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hf)
    (mul_nonneg (Real.exp_pos _).le hlog0)).trans
  exact first_exchange_scalar_cost hL hP hPL (coefficientMass_nonneg I a)

theorem positive_two_exchange_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L ^ (375 / 512 : ℝ)) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hn : ∀ n ∈ I, 0 < n) (hnPlo : ∀ n ∈ I, P ≤ (n : ℝ))
    (hnPhi : ∀ n ∈ I, (n : ℝ) ≤ 2 * P)
    (hgap : ∀ (N : ℕ+) (T : ℝ), 1 / 4 ≤ T → RadialGap N.pos T I hn0) :
    exceptionalRealMean L U (L ^ (31 / 16 : ℝ) / P) I a hn0 ≤
      Real.exp 2300000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC1 : 1 ≤ L ^ (15 / 16 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hC0 : 0 < L ^ (15 / 16 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hf : ∀ (i : Fin 18) (t : ℝ),
      exceptionalRealMean ((2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)) U
          (((2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)) ^ (57 / 32 : ℝ) / P)
          I (spectralTwist a t) hn0 ≤
        Real.exp 1100000 * (1 + Real.log (2 * ((2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)))) *
          ((2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ)) * coefficientMass I a := by
    intro i t
    have hpow : (1 : ℝ) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
    have hlevel : L ^ (15 / 16 : ℝ) ≤ (2 : ℝ) ^ i.val * L ^ (15 / 16 : ℝ) := by nlinarith
    have hp := positive_first_exchange_bound (hC1.trans hlevel) hP
      (second_exchange_length_admissible hL hPL hlevel) U hU I (spectralTwist a t)
      hn0 hn hnPlo hnPhi hgap
    simpa only [coefficientMass, spectralTwist_norm] using hp
  have hsup := second_exchange_envelope_of_first_bounds hL hP U I a hn0 hf
  obtain ⟨hC, hY, hratio, hbase, hlog⟩ := second_exchange_parameters hL hP hPL
  have hone := positive_once_exchange_bound hL hP hY (by simpa only [hratio] using hC)
    U hU I a hn hnPlo hnPhi hgap
  rw [hratio] at hone
  have hlog0 : 0 ≤ 1 + Real.log (2 * (L ^ (31 / 16 : ℝ) / P)) := by
    have hh := Real.log_nonneg (show 1 ≤ 2 * (L ^ (31 / 16 : ℝ) / P) by linarith)
    linarith
  calc
    _ ≤ Real.exp 1000000 * (1 + Real.log (2 * (L ^ (31 / 16 : ℝ) / P))) *
        ((L + P + L ^ (15 / 16 : ℝ)) * coefficientMass I a +
          Real.exp 1200000 * (1 + Real.log (2 * L)) * L * coefficientMass I a) :=
      hone.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsup)
        (mul_nonneg (Real.exp_pos _).le hlog0))
    _ ≤ Real.exp 2300000 * (1 + Real.log (2 * L)) ^ 2 * L * coefficientMass I a :=
      second_exchange_scalar_cost hL hP hPL (coefficientMass_nonneg I a)

end
end Erdos287.SpectralProbe.TwoExchange
