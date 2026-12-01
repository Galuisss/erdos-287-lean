import Erdos287.ClassicalDI.SharedShort.FirstTail.Family

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

/-- The original P guard supplies the sharp active long-WF support without changing f or T. -/
theorem actualPairCarrierRootWeight_active_main_le
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    {Slo Rcap : ℝ} (hSlo : 0 < Slo) (hshort : Slo ≤ (short : ℝ))
    (hPmain : ∀ p ∈ P, (p.1 : ℝ) ≤ Rcap * Slo)
    (i : Dispersion.ActualDensityRoot A e N S T short)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0) : (i.1.val.2 : ℝ) ≤ Rcap := by
  have hp : (i.1.val.2 * short, i.1.val.1) ∈ P := by
    by_contra hp
    exact hi (by simp only [actualPairCarrierRootWeight, ite_eq_right hp])
  apply (mul_le_mul_iff_left₀ hSlo).mp
  calc
    (i.1.val.2 : ℝ) * Slo ≤ (i.1.val.2 : ℝ) * short :=
      mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg _)
    _ ≤ Rcap * Slo := by
      simpa only [Nat.cast_mul] using hPmain _ hp

theorem actual_boxed_period_le_sharp
    (P : Finset (ℕ × ℕ)) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    {Qcap Rcap Scap : ℝ} (hQ0 : 0 ≤ Qcap) (hR0 : 0 ≤ Rcap) (hS0 : 0 ≤ Scap)
    (hQ : ∀ q ∈ S, (q : ℝ) ≤ Qcap) {Slo : ℝ} (hSlo : 0 < Slo)
    (hPmain : ∀ p ∈ P, (p.1 : ℝ) ≤ Rcap * Slo)
    (hshortLower : Slo ≤ (short : ℝ)) (hs : (short : ℝ) ≤ Scap) (i z : Dispersion.ActualDensityRoot A e N S T short)
    (hi : actualPairCarrierRootWeight P hN f i ≠ 0)
    (hz : actualPairCarrierRootWeight P hN f z ≠ 0) :
    (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ) ≤
      (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * Scap * Qcap ^ 2 * Rcap ^ 2 := by
  let F := Dispersion.zeroModeFixedModulus A (e (.inl 0))
  have he (v : Dispersion.ActualDensityRoot A e N S T short) :
      Dispersion.actualDensityModulus v = (F * short) * Native.actualSharedComposite v := by
    dsimp only [Dispersion.actualDensityModulus, Native.actualSharedComposite, F, Dispersion.zeroModeFixedModulus]
    ring
  have hqr (v : Dispersion.ActualDensityRoot A e N S T short)
      (hv : actualPairCarrierRootWeight P hN f v ≠ 0) :
      (Native.actualSharedComposite v : ℝ) ≤ Qcap * Rcap := by
    have hq := hQ v.1.val.1 (mem_product.mp (mem_filter.mp v.1.property).1).1
    have hr := actualPairCarrierRootWeight_active_main_le P hN f hSlo hshortLower hPmain v hv
    change ((v.1.val.1 * v.1.val.2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul hq hr (Nat.cast_nonneg _) hQ0
  have hl := Nat.le_of_dvd
    (Nat.mul_pos (Native.actualSharedComposite_pos i) (Native.actualSharedComposite_pos z))
    (Nat.lcm_dvd_mul (Native.actualSharedComposite i) (Native.actualSharedComposite z))
  rw [he i, he z, Nat.lcm_mul_left, Nat.cast_mul]
  calc
    _ ≤ ((F * short : ℕ) : ℝ) * ((Native.actualSharedComposite i : ℝ) * (Native.actualSharedComposite z : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Nat.cast_nonneg _)
    _ ≤ ((F : ℝ) * Scap) * ((Qcap * Rcap) * (Qcap * Rcap)) :=
      mul_le_mul (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg F))
        (mul_le_mul (hqr i hi) (hqr z hz) (Nat.cast_nonneg _) (mul_nonneg hQ0 hR0))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg F) hS0)
    _ = _ := by dsimp only [F]; ring

theorem actual_hb_boxed_frequency_tail_sharp_M0 {n : ℕ}
    {A : IntegerTemplate sieveDimension} {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ℕ → ArithmeticFunction ℂ)     (hf : ∀ s r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ)
    (hS : S ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : T ⊆ typeIWFCarrier N) {Qcap Rcap Scap : ℝ}
    (hQ0 : 0 ≤ Qcap) (hR0 : 0 ≤ Rcap) (hS0 : 0 ≤ Scap)
    (hQcap : Qcap ≤ N ^ (1 / 10 : ℝ)) (hRcap : Rcap ≤ N ^ (1 / 2 : ℝ))
    (hScap : Scap ≤ N ^ (1 / 2 : ℝ))
    (hAux : ∀ q ∈ S, (q : ℝ) ≤ Qcap) {Slo : ℝ} (hSlo : 0 < Slo)
    (hPmain : ∀ p ∈ P, (p.1 : ℝ) ≤ Rcap * Slo)
    (hQlower : ∀ s ∈ Q, Slo ≤ (s : ℝ))
    (hQ : ∀ s ∈ Q, 0 < s ∧ (s : ℝ) ≤ Scap)
    {M Y : ℝ} (hM : 1 ≤ M) (hMx : M ≤ N ^ (3 : ℕ)) (hY : 0 < Y) (L R : ℝ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ N ^ (3 : ℕ))
    (hmn : ∀ m ∈ V, ∀ v ∈ V, M * ((m : ℝ) + v) ≤ 10 * Y)
    {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (he : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (he i).val ≤ box (he 0).val) {Vscale : ℝ}
    (hVupper : Vscale ≤ Real.exp (Real.log N / 3))
    (hprodHB : (∏ i, (2 : ℝ) ^ box (he i).val) ≤ 2 * Vscale)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N S T s → Dispersion.ActualDensityRoot A e N S T s → ℕ → ℕ → Prop) :
    let B := (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * Scap * Qcap ^ 2 * Rcap ^ 2
    let F := fun s => typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V
        (hbRawShortColumn U j a box selection) (mask s) DICutoff.order DICutoff.order
          (show 0 < M from zero_lt_one.trans_le hM) (Y * N ^ (-typeISmoothingExponent)) L R
    ‖(∑ s ∈ Q, ∑' h : ℤ, if h = 0 then 0 else F s h) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊,
        ∑ s ∈ Q, if h = 0 then 0 else F s h‖ ≤ N ^ (-77 : ℝ) := by
  dsimp only
  let B := (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * Scap * Qcap ^ 2 * Rcap ^ 2
  let β := hbRawShortColumn U j a box selection
  let F := fun s => typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T s)
    Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V β (mask s)
      DICutoff.order DICutoff.order (show 0 < M from zero_lt_one.trans_le hM)
        (Y * N ^ (-typeISmoothingExponent)) L R
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hSx : Scap ≤ N ^ (3 : ℕ) := hScap.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) ≤ (3 : ℕ))).trans_eq
      (Real.rpow_natCast N 3))
  have hcardQ : (Q.card : ℝ) ≤ N ^ (3 : ℕ) :=
    (typeIIShared_card_le_real_cap Q hS0 hQ).trans hSx
  have hcardV : (V.card : ℝ) ≤ N ^ (3 : ℕ) :=
    typeIIShared_card_le_real_cap V (pow_nonneg hN0.le _) hV
  have hβ : (∑ m ∈ V, ‖β m‖) ≤ N ^ (4 : ℕ) :=
    typeIIShared_hb_short_norm_mass_M26 hk U j a box selection he hmax (Threshold.legacy_quarter_le hN) hVupper hprodHB V hV hcardV
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hBx : B ≤ N ^ (2 : ℕ) :=
    actual_frequency_box_budget_M0 A e hD hN hQ0 hR0 hS0 hQcap hRcap hScap
  have hp (s : ℕ) (hs : s ∈ Q) :
      ‖(∑' h : ℤ, if h = 0 then 0 else F s h) -
        ∑ h ∈ DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊,
          if h = 0 then 0 else F s h‖ ≤ N ^ (-80 : ℝ) := by
    exact actual_frequency_tail_M0 hN hD P hP (f s) (hf s) hS hT
      (hQ s hs).1 ((hQ s hs).2.trans hSx) hM hMx hY hB0 hBx
      (fun i z hi hz => actual_boxed_period_le_sharp P hN (f s) hQ0 hR0 hS0 hAux
        hSlo hPmain (hQlower s hs) (hQ s hs).2 i z hi hz) L R V β hβ hmn (mask s)
  apply (typeIIShared_sum_family_tail_bound Q
    (DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊)
    (fun s h => if h = 0 then 0 else F s h) (fun _ => N ^ (-80 : ℝ)) hp).trans
  calc
    _ = (Q.card : ℝ) * N ^ (-80 : ℝ) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (3 : ℕ) * N ^ (-80 : ℝ) := mul_le_mul_of_nonneg_right hcardQ (Real.rpow_nonneg hN0.le _)
    _ = N ^ (-77 : ℝ) := by rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0]; norm_num

theorem actualRootFamily_truncation_sharp_M0 {n : ℕ}
    {A : IntegerTemplate sieveDimension} {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, (p.1 : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (f : ℕ → ArithmeticFunction ℂ)     (hf : ∀ s r, ‖f s r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (S T Q : Finset ℕ)
    (hS : S ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hT : T ⊆ typeIWFCarrier N) {Qcap Rcap Scap : ℝ}
    (hQ0 : 0 ≤ Qcap) (hR0 : 0 ≤ Rcap) (hS0 : 0 ≤ Scap)
    (hQcap : Qcap ≤ N ^ (1 / 10 : ℝ)) (hRcap : Rcap ≤ N ^ (1 / 2 : ℝ))
    (hScap : Scap ≤ N ^ (1 / 2 : ℝ))
    (hAux : ∀ q ∈ S, (q : ℝ) ≤ Qcap) {Slo : ℝ} (hSlo : 0 < Slo)
    (hPmain : ∀ p ∈ P, (p.1 : ℝ) ≤ Rcap * Slo)
    (hQlower : ∀ s ∈ Q, Slo ≤ (s : ℝ))
    (hQ : ∀ s ∈ Q, 0 < s ∧ (s : ℝ) ≤ Scap)
    {M Y : ℝ} (hM : 1 ≤ M) (hMx : M ≤ N ^ (3 : ℕ)) (hY : 0 < Y) (L R : ℝ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ N ^ (3 : ℕ))
    (hmn : ∀ m ∈ V, ∀ v ∈ V, M * ((m : ℝ) + v) ≤ 10 * Y)
    {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (he : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (he i).val ≤ box (he 0).val) {Vscale : ℝ}
    (hVupper : Vscale ≤ Real.exp (Real.log N / 3))
    (hprodHB : (∏ i, (2 : ℝ) ^ box (he i).val) ≤ 2 * Vscale)
    (mask : ∀ s, Dispersion.ActualDensityRoot A e N S T s → Dispersion.ActualDensityRoot A e N S T s → ℕ → ℕ → Prop) :
    let B := (Dispersion.zeroModeFixedModulus A (e (.inl 0)) : ℝ) * Scap * Qcap ^ 2 * Rcap ^ 2
    let F := fun s => typeIISharedPairProductFrequencyFamily (ι := Dispersion.ActualDensityRoot A e N S T s)
      Dispersion.actualDensityModulus Dispersion.actualDensityResidue (actualPairCarrierRootWeight P hN (f s)) V
        (hbRawShortColumn U j a box selection) (mask s) DICutoff.order DICutoff.order
          (show 0 < M from zero_lt_one.trans_le hM) (Y * N ^ (-typeISmoothingExponent)) L R
    ‖actualRootFamily P hN f Q V (hbRawShortColumn U j a box selection) mask
      DICutoff.order DICutoff.order (show 0 < M from zero_lt_one.trans_le hM)
        (Y * N ^ (-typeISmoothingExponent)) L R -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊typeIISharedFrequencyHeight N M B⌋₊,
        ∑ s ∈ Q, if h = 0 then 0 else F s h‖ ≤ N ^ (-77 : ℝ) := by
  dsimp only
  rw [actualRootFamily_poisson]
  exact actual_hb_boxed_frequency_tail_sharp_M0 hN hD P hP f hf S T Q hS hT
    hQ0 hR0 hS0 hQcap hRcap hScap hAux hSlo hPmain hQlower hQ hM hMx hY L R V hV hmn
    hk U j a box selection he hmax hVupper hprodHB mask


end
end Erdos287.ClassicalDI.SharedShort
