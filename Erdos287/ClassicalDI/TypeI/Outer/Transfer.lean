import Erdos287.ClassicalDI.TypeI.Outer.Counts

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension DICutoff.order

theorem outerWeighted16_budget_M0 {N X Z : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y L R : ℕ)
    (hM : 0 < M) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRM : (R : ℝ) ≤ 2 * M) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratioXZ : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y) (j i : ℕ) :
    let g₁ := typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) hM)
      (by exact_mod_cast hL) (by exact_mod_cast hR) j i
    let g₂ := typeILogWindowSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Y) hY) hX hZ
    (∫ p : ℝ × ℝ, FirstPoisson.jointWeight 16 g₁ g₂ p.1 p.2 ∂(volume.prod volume)) ≤
      N ^ (36 * typeISmoothingExponent + 7 * DITail.omega) := by
  intro g₁ g₂
  rw [integral_prod _ (FirstPoisson.jointWeight_integrable 16 g₁ g₂)]
  convert FirstPoisson.actual_jointWeight_budget hN M Y L R hM hY hL hR hLR hratio hRM hRN
    hX hZ hXZ hratioXZ hZY j i 16 (by omega) using 1 <;> norm_num [DITail.omega]

theorem actualFirstPrefixPrincipal_joint_bound_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N X Z : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (auxBlock mainBlock T S D : ℕ) (Mlong Y L R : ℕ)
    (hMlong : 0 < Mlong) (hY : 0 < Y) (hL : 0 < L) (hR : 0 < R)
    (hLR : L ≤ R) (hratio : R ≤ 4 * L) (hRMlong : (R : ℝ) ≤ 2 * Mlong) (hRN : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hX : 0 < X) (hZ : 0 < Z) (hXZ : X ≤ Z) (hratioXZ : Z ≤ 4 * X) (hZY : Z ≤ 2 * Y)
    (j i : ℕ) (V : Finset ℕ) (hV : V ⊆ Icc 1 Y) (β : ℕ → ℂ)
    (hT : (T : ℝ) ≤ N ^ (10 : ℕ)) (hS : (S : ℝ) ≤ N ^ (10 : ℕ)) (hYN : (Y : ℝ) ≤ N ^ (10 : ℕ))
    {Mscale H B : ℝ} (hMscale : 0 < Mscale) (hML : Mscale ≤ L) (hRMscale : (R : ℝ) ≤ 4 * Mscale)
    (hB : 0 ≤ B)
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
          B * (1 + |2 * Real.pi * (p.1 - p.2)|) ^ (16 : ℕ)) :
    let ψ := fun (v : ℕ) => typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := Mlong) hMlong) (typeILongWidth N Y)
      j i L R hL X Z v
    ‖actualFirstPrefixPrincipal A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g
      (actualTypeIPairCarrier e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) auxBlock mainBlock)
      T S ⌊N ^ typeISmoothingExponent⌋₊ D V β ψ (fun _ => H)‖ ≤
        N ^ (37 * typeISmoothingExponent + 10 * DITail.omega) * B := by
  intro ψ
  have hN0 := Threshold.pos_of_quarter_le hN
  let g₁ := typeIHBLogWindowSchwartz DICutoff.order (L := (L : ℝ)) (R := (R : ℝ))
    (typeILongWidth_pos hN0 (M := Mlong) hMlong) (by exact_mod_cast hL) (by exact_mod_cast hR) j i
  let g₂ := typeILogWindowSchwartz DICutoff.order (typeILongWidth_pos hN0 (M := Y) hY) hX hZ
  have hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi DICutoff.order (u / Mscale) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v))) := by
    intro v hv u
    exact typeIJointSchwartz_eq_log_profiles DICutoff.order
      (typeILongWidth_pos hN0 hMlong) (typeILongWidth_pos hN0 hY) hX hZ j i L R hL hR hMscale
      hML hRMscale (by exact_mod_cast (mem_Icc.mp (hV hv)).1) u
  have hb := actualFirstPrefixPrincipal_outer_bound_M0 A e hN f g auxBlock mainBlock T S D Y V hV β
    hT hS hYN ψ g₁ g₂ hMscale hB hψ hLocal
  have hm := outerWeighted16_budget_M0 hN Mlong Y L R hMlong hY hL hR hLR hratio hRMlong hRN
    hX hZ hXZ hratioXZ hZY j i
  apply hb.trans
  calc
    _ ≤ (N ^ (typeISmoothingExponent + 3 * DITail.omega) * B) *
        N ^ (36 * typeISmoothingExponent + 7 * DITail.omega) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      rw [show N ^ (37 * typeISmoothingExponent + 10 * DITail.omega) =
        N ^ (typeISmoothingExponent + 3 * DITail.omega) * N ^ (36 * typeISmoothingExponent + 7 * DITail.omega) by
          rw [← Real.rpow_add hN0]; congr 1; ring]
      ring

theorem outer_transfer_scalar {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) :
    N ^ (37 * typeISmoothingExponent + 10 * DITail.omega) *
      (x * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11)) ≤ x * x ^ (-(τ / 4)) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hx0 := hN0.trans_le hNx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le.trans hNx
  calc
    _ ≤ x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) *
        (x * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11)) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hN0.le hNx (by norm_num [typeISmoothingExponent, DITail.omega])) (by positivity)
    _ = x * x ^ (37 * typeISmoothingExponent + 10 * DITail.omega - τ / 4 - 2 / (10 : ℝ) ^ 11) := by
      have hp : x ^ (37 * typeISmoothingExponent + 10 * DITail.omega - τ / 4 - 2 / (10 : ℝ) ^ 11) =
          x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) * x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11) := by
        rw [show 37 * typeISmoothingExponent + 10 * DITail.omega - τ / 4 - 2 / (10 : ℝ) ^ 11 =
          (37 * typeISmoothingExponent + 10 * DITail.omega) + (-(τ / 4) - 2 / (10 : ℝ) ^ 11) by ring]
        exact Real.rpow_add hx0 _ _
      rw [hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by
      have hh : 37 * typeISmoothingExponent + 10 * DITail.omega ≤ 2 / (10 : ℝ) ^ 11 := by
        norm_num [typeISmoothingExponent, DITail.omega]
      linarith only [hh])) hx0.le

end
end Erdos287.ClassicalDI.TypeI
