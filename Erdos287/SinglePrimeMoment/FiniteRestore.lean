import Erdos287.SinglePrimeMoment.CappedProductSplit

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients ZeroMomentMellin EulerFactors

theorem near_one_ne_zero {z : ℂ} {a : ℝ} (hz : ‖z - 1‖ ≤ a) (ha : a < 1) : z ≠ 0 := by
  intro h
  simp only [h, zero_sub, norm_neg, norm_one] at hz
  linarith

theorem near_one_quotient_error {z w : ℂ} {a : ℝ}
    (hz : ‖z - 1‖ ≤ a) (hw : ‖w - 1‖ ≤ a) (ha : a ≤ 1 / 4) :
    ‖z / w - 1‖ ≤ 4 * a := by
  have ha0 := (norm_nonneg _).trans hz
  have hw0 := near_one_ne_zero hw (by linarith)
  have hl := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one, norm_sub_rev] at hl
  have hlow : 1 / 2 ≤ ‖w‖ := by linarith
  have hnum : ‖z - w‖ ≤ 2 * a := by
    have heq : z - w = (z - 1) - (w - 1) := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [show z / w - 1 = (z - w) / w by field_simp, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hw0)).mpr
  nlinarith

theorem near_one_product_error {z w : ℂ} {a b : ℝ}
    (hz : ‖z - 1‖ ≤ a) (hw : ‖w - 1‖ ≤ b) (hb : b ≤ 1) :
    ‖z * w - 1‖ ≤ 2 * a + b := by
  have ha0 := (norm_nonneg _).trans hz
  have hnorm : ‖w‖ ≤ 2 := by
    have ht := norm_sub_norm_le w (1 : ℂ)
    rw [norm_one] at ht
    linarith
  rw [show z * w - 1 = (z - 1) * w + (w - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have ht := mul_le_mul hz hnorm (norm_nonneg _) ha0
  linarith

theorem restore_quotient_bound {A B M K Q P : ℂ} {a b : ℝ}
    (hM : M ≠ 0) (hK : K ≠ 0) (hP : P ≠ 0) (hMK : M = K * Q)
    (hA : ‖A / M - 1‖ ≤ a) (hB : ‖B / K - 1‖ ≤ a) (ha : a ≤ 1 / 4)
    (hQ : ‖Q / P - 1‖ ≤ b) (hb : b ≤ 1) :
    B ≠ 0 ∧ ‖(A / B) / P - 1‖ ≤ 8 * a + b := by
  have hY := near_one_ne_zero hB (by linarith)
  have hB0 : B ≠ 0 := (div_ne_zero_iff.mp hY).1
  have hQ0 : Q ≠ 0 := by intro h; simp [h] at hMK; exact hM hMK
  constructor
  · exact hB0
  have hratio : (A / B) / Q = (A / M) / (B / K) := by
    rw [hMK]
    field_simp
  have hquot : ‖(A / B) / Q - 1‖ ≤ 4 * a := by
    rw [hratio]
    exact near_one_quotient_error hA hB ha
  have heq : (A / B) / P = ((A / B) / Q) * (Q / P) := by field_simp
  rw [heq]
  exact (near_one_product_error hquot hQ hb).trans_eq (by ring)

theorem markedFinite_correction_error {k n U : ℕ} (e : (Fin 1 ⊕ Fin n) ≃ Fin k)
    (hn : 1 ≤ n) (hU : 100 * k ^ 2 ≤ U) (P : Finset ℕ)
    (hPprime : ∀ p ∈ P, p.Prime) (hPlarge : ∀ p ∈ P, U < p)
    {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    ‖(∏ p ∈ P, markedPrimeFactor N (e (.inl 0)) p s t) /
      (∏ p ∈ P, markedPrimeModel N (e (.inl 0)) p s t) - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U := by
  have hnk := retained_dimension_le e
  have hu : 100 * n ^ 2 ≤ U := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnk 2)).trans hU
  have ht := large_factor_product_relative_error hn hu P hPlarge (fun p ↦ (p : ℝ) - 1)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by linarith)
    (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r))))
    (fun _ ↦ (BFMCoefficients.mellinShift_re_pos hN _).le) (fun _ ↦ (BFMCoefficients.mellinShift_re_pos hN _).le)
  have hprod : (∏ p ∈ P, markedPrimeFactor N (e (.inl 0)) p s t) =
      ∏ p ∈ P, primeLocalFactor p ((p : ℝ) - 1) (fun r ↦ mellinShift N (s (e (.inr r))))
        (fun r ↦ mellinShift N (t (e (.inr r)))) :=
    Finset.prod_congr rfl fun p hp ↦ markedPrimeFactor_eq_localFactor (hPprime p hp) N e s t
  simp_rw [hprod, markedPrimeModel_eq e]
  apply ht.trans
  gcongr

theorem twoMarkedFinite_correction_error {k n U : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (hn : 1 ≤ n) (hU : 100 * k ^ 2 ≤ U) (P : Finset ℕ)
    (hPprime : ∀ p ∈ P, p.Prime) (hPlarge : ∀ p ∈ P, U < p)
    {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    ‖(∏ p ∈ P, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) /
      (∏ p ∈ P, twoMarkedPrimeModel N (e (.inl 0)) (e (.inl 1)) p s t) - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U := by
  have hnk := retained_dimension_le e
  have hu : 100 * n ^ 2 ≤ U := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnk 2)).trans hU
  have ht := large_factor_product_relative_error hn hu P hPlarge (fun p ↦ (p : ℝ) - 1)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by linarith)
    (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r))))
    (fun _ ↦ (BFMCoefficients.mellinShift_re_pos hN _).le) (fun _ ↦ (BFMCoefficients.mellinShift_re_pos hN _).le)
  have hprod : (∏ p ∈ P, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) =
      ∏ p ∈ P, primeLocalFactor p ((p : ℝ) - 1) (fun r ↦ mellinShift N (s (e (.inr r))))
        (fun r ↦ mellinShift N (t (e (.inr r)))) :=
    Finset.prod_congr rfl fun p hp ↦ twoMarkedPrimeFactor_eq_localFactor (hPprime p hp) N e s t
  simp_rw [hprod, twoMarkedPrimeModel_eq e]
  apply ht.trans
  gcongr

theorem finiteRestore_relative_error {k n U y : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (hn : 1 ≤ n) (hU : 100 * k ^ 2 ≤ U) (P : Finset ℕ) (hP : P ⊆ Nat.primesLE y)
    (hPlarge : ∀ p ∈ P, U < p) (hy : 6 ≤ Real.log y)
    {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ)
    (ha : 100 * (k : ℝ) ^ 2 / U ≤ 1 / 4)
    (hsmall : 16 * (‖mellinShift N (s (e (.inl 1)))‖ + ‖mellinShift N (t (e (.inl 1)))‖) * Real.log y ≤ 1) :
    (∏ p ∈ P, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) ≠ 0 ∧
    ‖((∏ p ∈ P, markedPrimeFactor N (e (.inl 0)) p s t) /
        (∏ p ∈ P, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) /
        finiteFrozenProduct P - 1‖ ≤
      800 * (k : ℝ) ^ 2 / U +
        16 * (‖mellinShift N (s (e (.inl 1)))‖ + ‖mellinShift N (t (e (.inl 1)))‖) * Real.log y := by
  classical
  let i := e (.inl 0)
  let j := e (.inl 1)
  have hpprime : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hP hp)
  have hij : i ≠ j := by
    intro h
    have hh := e.injective h
    have h01 := Sum.inl.inj hh
    have hv := congrArg Fin.val h01
    norm_num at hv
  have hk : 2 ≤ k := by
    have he := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at he
    omega
  have he1 : SieveModelIntegral.oneMarkedEquiv i (.inl 0) = i := SieveModelIntegral.oneMarkedEquiv_marked i
  have hA := markedFinite_correction_error (SieveModelIntegral.oneMarkedEquiv i) (by omega) hU P hpprime hPlarge hN s t
  rw [he1] at hA
  have hB := twoMarkedFinite_correction_error e hn hU P hpprime hPlarge hN s t
  have hM : (∏ p ∈ P, markedPrimeModel N i p s t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ markedPrimeModel_ne_zero (hpprime p hp) hN i s t
  have hK : (∏ p ∈ P, twoMarkedPrimeModel N i j p s t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ twoMarkedPrimeModel_ne_zero (hpprime p hp) hN i j s t
  have hMK : (∏ p ∈ P, markedPrimeModel N i p s t) =
      (∏ p ∈ P, twoMarkedPrimeModel N i j p s t) *
        finiteCoordinateModel P (mellinShift N (s j)) (mellinShift N (t j)) := by
    simp_rw [markedPrimeModel_restore N i j hij]
    rw [Finset.prod_mul_distrib]
    rfl
  have hz := (BFMCoefficients.mellinShift_re_pos hN (s j)).le
  have hw := (BFMCoefficients.mellinShift_re_pos hN (t j)).le
  have hL : 0 ≤ (‖mellinShift N (s j)‖ + ‖mellinShift N (t j)‖) * Real.log y :=
    mul_nonneg (by positivity) (by linarith)
  have hQ := finiteCoordinateModel_freeze hP hy hz hw (by dsimp [j] at *; nlinarith)
  have ht := restore_quotient_bound hM hK (finiteFrozenProduct_ne_zero hpprime) hMK hA hB ha hQ hsmall
  refine ⟨ht.1, ht.2.trans_eq ?_⟩
  dsimp [j]
  ring

end

end Erdos287.SinglePrimeMoment
