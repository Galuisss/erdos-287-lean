import Erdos287.ClassicalDI.SharedShort.UnitMixed.SquareMass
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SharedMixed.MixedBound

namespace Erdos287.ClassicalDI.SharedShort.UnitMixed
noncomputable section
open Finset MeasureTheory PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

theorem actualPairCarrierMixed_shared_M0 {n k : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N M Y V D : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hM1 : 1 ≤ M)
    (hY : 0 < Y) (hcut : 0 < D)
    (f : ArithmeticFunction ℂ) (H : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ H)
    (hH : H + 1 ≤ 3000000000000000000) (Aux T : Finset ℕ)
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N) (s : ℕ) (hs : 0 < s) (hsN : (s : ℝ) ≤ N ^ (3 : ℕ))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ)) (L R : ℝ) (mode : Bool × Bool)
    (hmode : mode = (true, false) ∨ mode = (false, true))
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (hk : k ≤ 7)
    (eHB : Fin (k + 1) ≃ ↥(selectionᶜ)) (hmax : ∀ i, box (eHB i).val ≤ box (eHB 0).val)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (eHB i).val) ≤ 2 * V)
    (hVN : 2 * V ≤ N ^ (3 : ℕ)) (hMV : 4 * M * V ≤ 10 * Y) :
    let w := Y * N ^ (-typeISmoothingExponent)
    ‖∑' h : ℤ, if h = 0 then 0 else Native.actualPairCarrierTermFrequency
      (A := A) (e := e) (S := Aux) (T := T) (short := s) mode P hN f
        DICutoff.order DICutoff.order hM w L R (Icc 1 ⌊2 * V⌋₊) (hbRawShortColumn U j a box selection) h‖ ≤
      (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) *
        (N ^ (11 / 10 : ℝ) * D / M + M / D + N ^ (11 / 20 : ℝ)) := by
  dsimp only
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  let w := Y * N ^ (-typeISmoothingExponent)
  let B := N ^ (2 * typeISmoothingExponent + DITail.omega)
  let Q := N ^ (11 / 20 : ℝ)
  let Z := ⌈5 * M⌉₊
  let β := hbRawShortColumn U j a box selection
  let q := fun i : Dispersion.ActualDensityRoot A e N Aux T s ↦ Dispersion.actualDensityModulus i
  let C := fun i : Dispersion.ActualDensityRoot A e N Aux T s ↦ SharedShort.actualPairCarrierRootWeight P hN f i
  let ψ := fun m n : ℕ ↦ pairProductSchwartz DICutoff.order DICutoff.order hM w L R w L R m n
  let K := Q ^ (2 : ℕ) * D / M + M / D + Q
  have hB1 : 1 ≤ B := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent, DITail.omega])
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hQ : 0 < Q := Real.rpow_pos_of_pos hN0 _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hV0 : 0 ≤ 2 * V := (by positivity : 0 ≤ ∏ i, (2 : ℝ) ^ box (eHB i).val).trans hprod
  have hmn (m : ℕ) (hm : m ∈ Icc 1 ⌊2 * V⌋₊) (n : ℕ) (hn : n ∈ Icc 1 ⌊2 * V⌋₊) :
      M * ((m : ℝ) + n) ≤ 10 * Y := by
    have hmV : (m : ℝ) ≤ 2 * V := (by exact_mod_cast (mem_Icc.mp hm).2 : (m : ℝ) ≤ ⌊2 * V⌋₊).trans (Nat.floor_le hV0)
    have hnV : (n : ℝ) ≤ 2 * V := (by exact_mod_cast (mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊2 * V⌋₊).trans (Nat.floor_le hV0)
    nlinarith only [mul_le_mul_of_nonneg_left hmV hM.le, mul_le_mul_of_nonneg_left hnV hM.le, hMV]
  have hz (m : ℕ) (hm : m ∈ Icc 1 ⌊2 * V⌋₊) (n : ℕ) (hn : n ∈ Icc 1 ⌊2 * V⌋₊) :
      (∫ x : ℝ, ‖ψ m n x‖) ≤ M * B :=
    (pairProductSchwartz_mean_cost_M26 (Threshold.legacy_quarter_le hN) hM hY L R m n (hmn m hm n hn)).1
  have ht (m : ℕ) (hm : m ∈ Icc 1 ⌊2 * V⌋₊) (n : ℕ) (hn : n ∈ Icc 1 ⌊2 * V⌋₊) :
      M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ m n : ℝ → ℂ) x‖) ≤ M * B :=
    (pairProductSchwartz_mean_cost_M26 (Threshold.legacy_quarter_le hN) hM hY L R m n (hmn m hm n hn)).2
  have hZ : (Z : ℝ) ≤ 6 * M := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 5 * M by positivity)
    dsimp only [Z]
    linarith only [hh, hM1]
  have hroot : (∑ i, ‖C i‖ * totientDivisorSquare (q i)) ≤ N ^ (5 * DITail.omega) / s := by
    have hh := actualSharedRootTotientSquareMass_M0 hN hD P hP f hf hH hAux hT hs hsN
    rw [show (5 : ℝ) / (10 : ℝ) ^ 18 = 5 * DITail.omega by norm_num [DITail.omega]] at hh
    simpa only [C, q, actualSharedRootTotientSquareMass] using hh
  have hβ := hbRawShortColumn_l1_M26 (Threshold.legacy_quarter_le hN) U j a box selection hk eHB hmax hVupper hprod hVN
  have hh := finite_root_pair_mixed_nonzero_on_support q (fun i ↦ Dispersion.actualDensityResidue i) C (Icc 1 ⌊2 * V⌋₊) β ψ Z mode hmode
    hM hB (mul_nonneg hM.le hB) hcut (fun i ↦ Dispersion.actualDensityResidue_coprime i)
    (fun i hi ↦ actualDensityModulus_bound_of_pairWeight_ne_zero hN hD P hP f i hi)
    (fun m hm n hn x ↦ by
      change star (pairProductCutoff DICutoff.order DICutoff.order M w L R w L R m n x : ℂ) =
        (pairProductCutoff DICutoff.order DICutoff.order M w L R w L R m n x : ℂ)
      simp)
    (fun m hm n hn ↦ pairProductSchwartz_zero _ _ hM w L R w L R m n Z (Nat.le_ceil _) )
    (fun m hm n hn u hu ↦ pairProductSchwartz_norm_le_one _ _ hM w L R m n u) hz ht
  have hcost : 4 * B * Q ^ 2 * D / M + ((Z : ℝ) + M * B) / D + 2 * Q ≤ 7 * B * K := by
    have h₁ : ((Z : ℝ) + M * B) / D ≤ 7 * B * (M / D) := by
      apply (div_le_div_of_nonneg_right (show (Z : ℝ) + M * B ≤ 7 * B * M from by
        nlinarith only [hZ, mul_le_mul_of_nonneg_left hB1 hM.le]) hcut.le).trans_eq
      ring
    have h₂ : 4 * B * Q ^ 2 * D / M ≤ 7 * B * (Q ^ 2 * D / M) := by
      have hn : 0 ≤ B * (Q ^ 2 * D / M) := by positivity
      calc
        _ = 4 * (B * (Q ^ 2 * D / M)) := by ring
        _ ≤ 7 * (B * (Q ^ 2 * D / M)) := mul_le_mul_of_nonneg_right (by norm_num) hn
        _ = _ := by ring
    have h₃ : 2 * Q ≤ 7 * B * Q := by
      nlinarith only [hQ.le, mul_le_mul_of_nonneg_right hB1 hQ.le]
    apply (add_le_add (add_le_add h₂ h₁) h₃).trans_eq
    dsimp only [K]
    ring
  change ‖∑' h : ℤ, if h = 0 then 0 else
    ∑ i : Dispersion.ActualDensityRoot A e N Aux T s, ∑ z : Dispersion.ActualDensityRoot A e N Aux T s,
      C i * star (C z) * ∑ m ∈ Icc 1 ⌊2 * V⌋₊, ∑ n ∈ Icc 1 ⌊2 * V⌋₊,
        β m * star (β n) * pairDispersionFrequency mode (ψ m n) (q i) (q z)
          (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h‖ ≤ _
  apply hh.trans
  have hroot2 := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (by unfold totientDivisorSquare; positivity)) hroot 2
  have hβ2 := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _) hβ 2
  apply (mul_le_mul (mul_le_mul hcost hroot2 (by positivity) (by positivity)) hβ2 (by positivity) (by positivity)).trans
  have hpow4 : (N ^ (5 * DITail.omega) / (s : ℝ)) ^ (2 : ℕ) = N ^ (10 * DITail.omega) / (s : ℝ) ^ 2 := by
    rw [div_pow, ← Real.rpow_mul_natCast hN0.le]; congr 2; ring
  have hpow2 : (N ^ (2 * DITail.omega)) ^ (2 : ℕ) = N ^ (4 * DITail.omega) := by
    rw [← Real.rpow_mul_natCast hN0.le]; congr 1; ring
  have hQ2 : Q ^ (2 : ℕ) = N ^ (11 / 10 : ℝ) := by
    dsimp only [Q]
    rw [← Real.rpow_mul_natCast hN0.le]
    norm_num
  have h28 : (28 : ℝ) ≤ N ^ DITail.omega :=
    (by norm_num : (28 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans (fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hN))
  calc
    _ = 28 * (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * K * (B * N ^ (10 * DITail.omega) * N ^ (4 * DITail.omega)) := by
      rw [hpow4, mul_pow, mul_pow, hpow2]
      norm_num only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      ring
    _ = 28 * (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * K * N ^ (2 * typeISmoothingExponent + 15 * DITail.omega) := by
      dsimp only [B]
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 2
      ring
    _ ≤ N ^ DITail.omega * (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * K * N ^ (2 * typeISmoothingExponent + 15 * DITail.omega) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h28 (div_nonneg (sq_nonneg _) (sq_nonneg _))) hK) (by positivity)
    _ = _ := by
      have hp (a b c d : ℝ) : a * b * c * d = b * (a * d) * c := by ring
      rw [hp, ← Real.rpow_add hN0]
      rw [show DITail.omega + (2 * typeISmoothingExponent + 15 * DITail.omega) =
        2 * typeISmoothingExponent + 16 * DITail.omega by ring]
      dsimp only [K, Q]
      change (V ^ (2 : ℕ) / (s : ℝ) ^ 2) * N ^ (2 * typeISmoothingExponent + 16 * DITail.omega) *
        (Q ^ (2 : ℕ) * D / M + M / D + Q) = _
      rw [hQ2]

end
end Erdos287.ClassicalDI.SharedShort.UnitMixed
