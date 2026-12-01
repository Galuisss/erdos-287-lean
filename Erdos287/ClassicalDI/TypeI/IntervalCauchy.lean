import Erdos287.ClassicalDI.TypeI.Interval
import Erdos287.ClassicalDI.TypeI.Gram.Actual

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

private theorem finite_two_three_exchange {ι κ ν μ ζ : Type*}
    (C : Finset ι) (V : Finset κ) (E : Finset ν) (F : Finset μ) (H : Finset ζ)
    (G : ι → κ → ν → μ → ζ → ℝ) :
    (∑ c ∈ C, ∑ v ∈ V, ∑ e ∈ E, ∑ f ∈ F, ∑ h ∈ H, G c v e f h) =
      ∑ e ∈ E, ∑ f ∈ F, ∑ h ∈ H, ∑ c ∈ C, ∑ v ∈ V, G c v e f h := by
  simpa only [sum_product] using sum_comm (s := C ×ˢ V) (t := E ×ˢ (F ×ˢ H))
    (f := fun p q => G p.1 p.2 q.1 q.2.1 q.2.2)

theorem actualFirstIntervalBlock_cauchy_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (auxBlock d : ℕ) (hd : 0 < d) (β : ℕ → ℂ) (M twist Y : ℝ) (L U : ℕ → ℕ)
    (R C V : Finset ℕ) (hC : ∀ c ∈ C, 0 < c ∧ ((d * c : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hβ : ∀ v ∈ V, ‖β v‖ ≤ N ^ (2 / (10 : ℝ) ^ 18))
    (hLU : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      L a.val ≤ U a.val)
    (hU : ∀ a : ActualAux A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock,
      (U a.val : ℝ) ≤ N ^ (3 : ℕ))
    (hR : ∀ r ∈ R, ((d * r : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ‖actualFirstIntervalBlock A e N hN1 f g auxBlock d β M twist Y L U R C V‖ ^ 2 ≤
      ((actualAuxCarrier A e N hN1 auxBlock).card : ℝ) * C.card * V.card *
        N ^ (6 / (10 : ℝ) ^ 18) * (2 * ((dyadicSlices (Icc 1 ⌊Y⌋₊)).card : ℝ)) *
          ∑ a : ActualAux A e N hN1 auxBlock, ∑ m : ZMod (carrierFourierModulus N),
            carrierFourierWeight N m * ∑ negative : Bool, ∑ b ∈ dyadicSlices (Icc 1 ⌊Y⌋₊),
              Gram.actualSignedBlockNorm A e N hN1 (additiveWFTwist f m) d a.val
                (unitRegularSign negative) M twist R (dyadicSlice (Icc 1 ⌊Y⌋₊) b) C V ^ 2 := by
  classical
  intro hN1
  have hN0 := Threshold.pos_of_quarter_le hN
  let E := ActualAux A e N hN1 auxBlock
  let B := dyadicSlices (Icc 1 ⌊Y⌋₊)
  let K : ℝ := 2 * (B.card : ℝ)
  let Z (a : E) (m : ZMod (carrierFourierModulus N)) (negative : Bool) (b c v : ℕ) : ℝ :=
    ‖actualFirstSignedRow A e N hN1 (additiveWFTwist f m) d c a.val v
      (unitRegularSign negative) M twist R (dyadicSlice (Icc 1 ⌊Y⌋₊) b)‖ ^ 2
  have hpoint (a : E) (c : ℕ) (hc : c ∈ C) (v : ℕ) (hv : v ∈ V) :
      ‖(squarefreeArithmeticFactor g (d * c) * β v) *
        actualFirstIntervalRow A e N hN1 f M twist Y d c a.val v (L a.val) (U a.val) R‖ ^ 2 ≤
      N ^ (6 / (10 : ℝ) ^ 18) * K *
        ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
          ∑ negative : Bool, ∑ b ∈ B, Z a m negative b c v := by
    have hcoef : ‖squarefreeArithmeticFactor g (d * c) * β v‖ ^ 2 ≤ N ^ (6 / (10 : ℝ) ^ 18) := by
      have hg' := actual_wf_factor_uniform_M26 (Threshold.legacy_quarter_le hN) g hg
        (Nat.mul_pos hd (hC c hc).1) (hC c hc).2
      have hh := mul_le_mul hg' (hβ v hv) (norm_nonneg _) (by positivity)
      rw [← norm_mul, ← Real.rpow_add hN0] at hh
      have hh' := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [← Real.rpow_mul_natCast hN0.le] at hh'
      convert hh' using 1 <;> congr 1 <;> norm_num
    have hi := actualFirstIntervalRow_majorant_M0 A e hN f M twist Y d c a.val v
      (L a.val) (U a.val) hd (hC c hc).1 (hLU a) (hU a) R hR
    have hi' : ‖actualFirstIntervalRow A e N hN1 f M twist Y d c a.val v (L a.val) (U a.val) R‖ ^ 2 ≤
        K * ∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m *
          ∑ negative : Bool, ∑ b ∈ B, Z a m negative b c v := by
      apply hi.trans
      have hh := sum_le_sum (s := (univ : Finset (ZMod (carrierFourierModulus N))))
        (fun m _ => mul_le_mul_of_nonneg_left
          (actualFirstFourierModel_sum_dyadic_cauchy A e N hN1 (additiveWFTwist f m)
            M twist Y d c a.val v R) (carrierFourierWeight_nonneg N m))
      convert hh using 1
      simp only [mul_sum, Z, K, B]
      apply sum_congr rfl
      intro m hm
      ring
    rw [norm_mul, mul_pow]
    have hh := mul_le_mul hcoef hi' (sq_nonneg _) (by positivity)
    convert hh using 1 <;> ring
  have hb := finite_box_norm_cauchy (univ : Finset E) C V
    (fun a c v => (squarefreeArithmeticFactor g (d * c) * β v) *
      actualFirstIntervalRow A e N hN1 f M twist Y d c a.val v (L a.val) (U a.val) R)
  have hs := sum_le_sum (s := (univ : Finset E)) (fun a _ => sum_le_sum (s := C)
    (fun c hc => sum_le_sum (s := V) (fun v hv => hpoint a c hc v hv)))
  have hsq (a : E) (m : ZMod (carrierFourierModulus N)) (negative : Bool) (b : ℕ) :
      Gram.actualSignedBlockNorm A e N hN1 (additiveWFTwist f m) d a.val
        (unitRegularSign negative) M twist R (dyadicSlice (Icc 1 ⌊Y⌋₊) b) C V ^ 2 =
        ∑ c ∈ C, ∑ v ∈ V, Z a m negative b c v :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
  simp only [← mul_sum]
  rw [show ((univ : Finset E).card : ℝ) = (actualAuxCarrier A e N hN1 auxBlock).card by
    simp only [E, card_univ, Fintype.card_coe]]
  simp_rw [hsq]
  have hex (a : E) := finite_two_three_exchange C V
    (univ : Finset (ZMod (carrierFourierModulus N))) (univ : Finset Bool) B
    (fun c v m negative b => carrierFourierWeight N m * Z a m negative b c v)
  simp only [← mul_sum] at hex
  simp_rw [hex]
  dsimp only [K]
  ring

end
end Erdos287.ClassicalDI.TypeI
