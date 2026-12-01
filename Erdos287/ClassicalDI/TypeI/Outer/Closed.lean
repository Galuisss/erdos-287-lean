import Erdos287.ClassicalDI.TypeI.Outer.Transfer

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension DICutoff.order

theorem actualFirstPrefixPrincipal_joint_transfer_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x X Z : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (f g : ArithmeticFunction ℂ)
    (auxBlock mainBlock T S D : ℕ) (Mlong Y L R : ℕ)
    (hMlong : 0 < Mlong) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRMlong : (R : ℝ) ≤ 2 * Mlong) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratioXZ : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (j i : ℕ) (V : Finset ℕ) (hV : V ⊆ Icc 1 Y) (β : ℕ → ℂ)
    (hT : (T : ℝ) ≤ N ^ (10 : ℕ)) (hS : (S : ℝ) ≤ N ^ (10 : ℕ)) (hYN : (Y : ℝ) ≤ N ^ (10 : ℕ))
    {Mscale H : ℝ} (hMscale : 0 < Mscale) (hML : Mscale ≤ L) (hRMscale : (R : ℝ) ≤ 4 * Mscale)
    (hLocal : ∀ p : ℝ × ℝ,
      ∀ d ∈ (Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊),
      ∀ br ∈ dyadicSlices ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)),
      ∀ bc ∈ dyadicSlices ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)),
      ∀ bv ∈ dyadicSlices (V.filter (fun v => β v ≠ 0)),
      ‖actualFirstIntervalBlock A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f g auxBlock d (outerLogTwist β p.2) Mscale (2 * Real.pi * (p.1 - p.2)) H
        (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
        (dyadicSlice ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)) br)
        (dyadicSlice ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)) bc)
        (dyadicSlice (V.filter (fun v => β v ≠ 0)) bv)‖ ≤
          x * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ) * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11)) :
    let ψ := fun (v : ℕ) => typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Mlong) hMlong) (typeILongWidth N Y)
      j i L R hL X Z v
    ‖actualFirstPrefixPrincipal A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
      (actualTypeIPairCarrier e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock mainBlock)
      T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ (fun _ => H)‖ ≤
        x * x ^ (-(τ / 4)) := by
  intro ψ
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hb := actualFirstPrefixPrincipal_joint_bound_M0 A e hN f g auxBlock mainBlock T S D Mlong Y L R
    hMlong hY hL hR hLR hratio hRMlong hRN hX hZ hXZ hratioXZ hZY j i V hV β hT hS hYN
    (B := x * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11)) hMscale hML hRMscale (by positivity) (by
      intro p d hd br hbr bc hbc bv hbv
      convert hLocal p d hd br hbr bc hbc bv hbv using 1 <;> ring)
  exact hb.trans (outer_transfer_scalar hN hNx)

theorem actualFirstPrefixPrincipal_joint_paid_transfer_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N x X Z : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (f g : ArithmeticFunction ℂ)
    (auxBlock mainBlock T S D : ℕ) (Mlong Y L R : ℕ)
    (hMlong : 0 < Mlong) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRMlong : (R : ℝ) ≤ 2 * Mlong) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratioXZ : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (j i : ℕ) (V : Finset ℕ) (hV : V ⊆ Icc 1 Y) (β : ℕ → ℂ)
    (hT : (T : ℝ) ≤ N ^ (10 : ℕ)) (hS : (S : ℝ) ≤ N ^ (10 : ℕ)) (hYN : (Y : ℝ) ≤ N ^ (10 : ℕ))
    {Mscale H : ℝ} (hMscale : 0 < Mscale) (hML : Mscale ≤ L) (hRMscale : (R : ℝ) ≤ 4 * Mscale)
    (hLocal : ∀ p : ℝ × ℝ,
      ∀ d ∈ (Icc 1 D).filter (· ≤ ⌊N ^ typeISmoothingExponent⌋₊),
      ∀ br ∈ dyadicSlices ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)),
      ∀ bc ∈ dyadicSlices ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)),
      ∀ bv ∈ dyadicSlices (V.filter (fun v => β v ≠ 0)),
      ‖actualFirstIntervalBlock A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
        f g auxBlock d (outerLogTwist β p.2) Mscale (2 * Real.pi * (p.1 - p.2)) H
        (fun _ => typeIMainLower N mainBlock) (fun _ => typeIMainUpper N mainBlock)
        (dyadicSlice ((Icc 1 (T / d)).filter (fun r => f (d * r) ≠ 0)) br)
        (dyadicSlice ((Icc 1 (S / d)).filter (fun c => g (d * c) ≠ 0)) bc)
        (dyadicSlice (V.filter (fun v => β v ≠ 0)) bv)‖ * x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) ≤
          x * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ) * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11)) :
    let ψ := fun (v : ℕ) => typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Mlong) hMlong) (typeILongWidth N Y)
      j i L R hL X Z v
    ‖actualFirstPrefixPrincipal A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
      (actualTypeIPairCarrier e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock mainBlock)
      T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ (fun _ => H)‖ ≤
        x * x ^ (-(τ / 4)) := by
  intro ψ
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le.trans hNx
  have hcost : 1 ≤ x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) :=
    Real.one_le_rpow hx1 (by norm_num [typeISmoothingExponent, DITail.omega])
  apply actualFirstPrefixPrincipal_joint_transfer_M0 A e hN hNx f g auxBlock mainBlock T S D Mlong Y L R
    hMlong hY hL hR hLR hratio hRMlong hRN hX hZ hXZ hratioXZ hZY j i V hV β hT hS hYN hMscale hML hRMscale
  intro p d hd br hbr bc hbc bv hbv
  exact (le_mul_of_one_le_right (norm_nonneg _) hcost).trans (hLocal p d hd br hbr bc hbc bv hbv)

end
end Erdos287.ClassicalDI.TypeI
