import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Tail.GammaBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Gamma
import Erdos287.DITail.Fixed

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeISecondTail_weighted_cauchy {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (G : ι → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ) * G i‖ ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖G i‖ ^ 2 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)] using
    finite_weighted_cauchy s (fun i ↦ (w i : ℂ)) G

attribute [local irreducible] sieveDimension M26 typeIFirstGammaModulus

theorem typeISecondGammaTailEnergy_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock Hcut : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (B : ℤ)
    (D C V₀ : ℝ)
    (Vs Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (Ws : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ) :
    typeISecondGammaTailEnergy A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B D C V₀ Vs Cs Ws univ =
      typeISecondGammaTailEnergy A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B D C V₀ Vs Cs Ws
        (typeIFirstGammaSmallAux A e N hN auxBlock mainBlock Hcut) +
      typeISecondGammaTailEnergy A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H B D C V₀ Vs Cs Ws
        (typeIFirstGammaLargeAux A e N hN auxBlock mainBlock Hcut) := by
  classical
  unfold typeISecondGammaTailEnergy typeIFirstGammaSmallAux typeIFirstGammaLargeAux
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro aux haux
  by_cases hh : Hcut < typeIFirstGammaModulus A e N hN auxBlock mainBlock aux
  · simp only [hh, not_le.mpr hh, ite_true, ite_false, add_zero]
  · simp only [hh, le_of_not_gt hh, ite_true, ite_false, zero_add]

def typeISecondGammaTailError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (D C V₀ : ℝ)
    (Vs Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (Ws : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ) : ℂ :=
  typeISecondGammaSource A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H
    (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order) D C Vs Cs Ws -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊DITail.height N V₀ C D⌋₊,
        typeISecondGammaFrequency A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H
          (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order) D C Vs Cs Ws h

theorem typeISecondGammaTailError_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (D C V₀ : ℝ)
    (Vs Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (Ws : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ) :
    typeISecondGammaTailError A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H D C V₀ Vs Cs Ws =
      ∑ p : TypeISecondGammaClass A e N hN auxBlock mainBlock,
        (actualAuxiliaryRootMass A e N hN p.1.val : ℂ) *
          typeISecondNativeTailError f d R₀ H₀ ξ R H
            (typeIFirstGammaModulus A e N hN auxBlock mainBlock p.1) p.2.1 p.2.2
            ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))) N D C V₀
            (typeISecondGammaUnit A e N hN auxBlock mainBlock p.1) (Vs p.1) (Cs p.1) (Ws p.1) := by
  classical
  unfold typeISecondGammaTailError typeISecondGammaSource typeISecondGammaFrequency
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  simp only [typeISecondNativeTailError, typeISecondGammaB, typeISecondNativeB, mul_sub, mul_sum]
  rfl

theorem typeISecondGammaTailError_cauchy {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (D C V₀ : ℝ)
    (Vs Cs : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℕ+)
    (Ws : TypeIFirstGammaAux A e N hN auxBlock mainBlock → Finset ℤ) :
    ‖typeISecondGammaTailError A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H D C V₀ Vs Cs Ws‖ ^ 2 ≤
      (∑ p : TypeISecondGammaClass A e N hN auxBlock mainBlock,
        actualAuxiliaryRootMass A e N hN p.1.val) *
      typeISecondGammaTailEnergy A e N hN auxBlock mainBlock f d R₀ H₀ ξ R H
        ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))) D C V₀ Vs Cs Ws univ := by
  classical
  rw [typeISecondGammaTailError_eq]
  have hh := typeISecondTail_weighted_cauchy
    (univ : Finset (TypeISecondGammaClass A e N hN auxBlock mainBlock))
    (fun p ↦ actualAuxiliaryRootMass A e N hN p.1.val)
    (fun p ↦ actualAuxiliaryRootMass_nonneg A e N hN p.1.val)
    (fun p ↦ typeISecondNativeTailError f d R₀ H₀ ξ R H
      (typeIFirstGammaModulus A e N hN auxBlock mainBlock p.1) p.2.1 p.2.2
      ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))) N D C V₀
      (typeISecondGammaUnit A e N hN auxBlock mainBlock p.1) (Vs p.1) (Cs p.1) (Ws p.1))
  convert hh using 1
  simp only [typeISecondGammaTailEnergy, Fintype.sum_sigma, Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro aux haux
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]

end

end Erdos287.PairPrimeMoment


namespace Erdos287.DITail

noncomputable section
open Finset
open scoped SchwartzMap FourierTransform

theorem block_absolute_tail_bound (r j : ℕ) (hj : j ≤ r + 1) (hj2 : 2 ≤ j)
    {D H Y : ℝ} (hD : 0 < D) (hH : 2 ≤ H) (hY : 0 ≤ Y) (C : ℝ)
    (Us Vs : Finset ℕ+) (F : Finset ℤ) (Cs : Finset ℕ+)
    (B : ℕ+ → ℕ+ → ℤ → ℂ)
    (hqD : ∀ v ∈ Vs, ∀ c ∈ Cs, (DIPoisson.cellModulus v c : ℝ) / D ≤ H * Y) :
    (∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs},
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r)
        (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h.val‖) ≤
      20 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H * cellL1 Us Vs F Cs B := by
  let K := 5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * cellL1 Us Vs F Cs B
  have hL : 0 ≤ cellL1 Us Vs F Cs B := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹ := by
    have hh : H < |(h.val : ℝ)| := by
      have hh' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt (by linarith)).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh'
    unfold DIPoisson.blockFrequency
    calc
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1 * DIPoisson.cellFrequency
            (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
            D C a.1.1 a.1.2 a.2.2 a.2.1 h.val‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ DIPoisson.blockCells Us Vs F Cs,
          ‖B a.1.1 a.1.2 a.2.1‖ *
            (5 * D * (16 * (r + 1 : ℝ)) ^ j * Y ^ j * H ^ 2 * ((h.val : ℝ) ^ 2)⁻¹) := by
        apply sum_le_sum
        intro a ha
        have ha' := mem_product.mp ha
        have hav := (mem_product.mp ha'.1).2
        have hac := (mem_product.mp ha'.2).2
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (cellFrequency_tail_bound r j hj hj2 hD (by linarith) hY C _ _ _ _ _
            (hqD _ hav _ hac) hh) (norm_nonneg _)
      _ = _ := by rw [← sum_mul]; dsimp [K, cellL1]; ring
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      (DIPoisson.summable_norm_blockFrequency _ _ hD C Us Vs F Cs B |>.subtype _).tsum_le_tsum
        hpoint (hs.mul_left K)
    _ = K * (∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) := tsum_mul_left
    _ ≤ K * (4 / H) := mul_le_mul_of_nonneg_left (real_square_reciprocal_tail hH) hK
    _ = _ := by dsimp [K]; field_simp; ring

theorem physical_absolute_tail_bound (r : ℕ) (hr : 2 ≤ r) {X D C U V W : ℝ}
    (hX : 1 ≤ X) (hD : 1 ≤ D) (hDX : D ≤ X)
    (hC : 1 ≤ C) (hCX : C ≤ X) (_hU : 1 ≤ U) (hUX : U ≤ X)
    (hV : 1 ≤ V) (hVX : V ≤ X) (_hW : 1 ≤ W) (hWX : W ≤ X)
    (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    (∑' h : {h : ℤ // ⌊height X V C D⌋₊ < h.natAbs},
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r)
        (DICutoff.schwartzPhi r)
        D C Us Vs F Cs B h.val‖) ≤
      100000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (6 - omega * r) *
        Real.sqrt (coefficientMass Us Vs F B) := by
  have hX0 : 0 < X := by linarith
  have hD0 : 0 < D := by linarith
  have hlen := length_mul_height_le hX hD0 hDX (by linarith) hVX (by linarith) hCX
  have hcard : (Cs.card : ℝ) ≤ 5 * X :=
    (DIZeroFrequency.card_pnat_le Cs (by linarith : 0 ≤ 5 * C) hCs).trans (by linarith)
  have hL1 := coefficientL1_le Us Vs F B hX
    (fun u hu ↦ (hUs u hu).trans (by linarith))
    (fun v hv ↦ (hVs v hv).trans (by linarith)) (hF.trans (by linarith))
  have hraw := block_absolute_tail_bound r r (Nat.le_succ _) hr hD0 (height_ge_two hX)
    (Real.rpow_nonneg hX0.le _) C Us Vs F Cs B
    (fun v hv c hc ↦ modulus_div_le_height hX hD0 v c (hVs v hv) (hCs c hc))
  have hcoef0 : 0 ≤ coefficientL1 Us Vs F B :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
  have hheight : 0 ≤ height X V C D := (by linarith [height_ge_two (V := V) (C := C) (D := D) hX])
  have hpow : (X ^ (-omega)) ^ r * X ^ omega * X ^ (5 : ℕ) =
      X ^ (5 + omega - omega * r) := by
    rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_natCast X 5,
      ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-omega)) ^ r) *
        (D * height X V C D) * (Cs.card : ℝ) * coefficientL1 Us Vs F B := by
      convert hraw using 1
      rw [cellL1_eq]
      ring
    _ ≤ (20 * (16 * (r + 1 : ℝ)) ^ r * (X ^ (-omega)) ^ r) *
        (10 * X ^ omega * X ^ 2) * (5 * X) *
          (3 * X ^ 2 * Real.sqrt (coefficientMass Us Vs F B)) := by
      gcongr
    _ = 3000 * (16 * (r + 1 : ℝ)) ^ r * X ^ (5 + omega - omega * r) *
        Real.sqrt (coefficientMass Us Vs F B) := by
      rw [← hpow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 16 * (r + 1 : ℝ)) r] :
        (3000 : ℝ) * (16 * (r + 1 : ℝ)) ^ r ≤ 100000 * (16 * (r + 1 : ℝ)) ^ r)
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith [omega_le_one]))
        (by positivity) (by positivity)

theorem fixed_absolute_tail_bound {X D C U V W : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    (hD : 1 ≤ D) (hDX : D ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hU : 1 ≤ U) (hUX : U ≤ X) (hV : 1 ≤ V) (hVX : V ≤ X)
    (hW : 1 ≤ W) (hWX : W ≤ X) (Us Vs Cs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hCs : ∀ c ∈ Cs, ((c : ℕ) : ℝ) ≤ 5 * C)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    (∑' h : {h : ℤ // ⌊height X V C D⌋₊ < h.natAbs},
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs F Cs B h.val‖) ≤
      X ^ (-90 : ℝ) * Real.sqrt (coefficientMass Us Vs F B) := by
  have hX0 := pos_of_M26_quarter_le hX
  have hX1 : 1 ≤ X := (one_le_log_of_M26_quarter_le hX).trans (Real.log_le_self hX0.le)
  have hr : 2 ≤ DICutoff.order := by unfold DICutoff.order; norm_num
  have hA := DIThreshold.cutoff_constant_le_M26 hX
    (j := DICutoff.order) (show DICutoff.order ≤ 10 ^ 20 from le_refl _)
  have hpay := DIThreshold.tail_power_budget_M26 hX
    (j := DICutoff.order) (show 10 ^ 20 ≤ DICutoff.order from le_refl _) hA
  have he : 6 - omega * (DICutoff.order : ℝ) =
      6 - (DICutoff.order : ℝ) / (10 : ℝ) ^ 18 := by unfold omega; ring
  have hpay' : (100000 : ℝ) * (16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order *
      X ^ (6 - omega * DICutoff.order) ≤ X ^ (-90 : ℝ) := by
    simpa only [he, show (10 : ℝ) ^ 5 = 100000 by norm_num] using hpay
  exact (physical_absolute_tail_bound DICutoff.order hr hX1 hD hDX hC hCX hU hUX hV hVX hW hWX
    Us Vs Cs F hUs hVs hCs hF B).trans
      (mul_le_mul_of_nonneg_right hpay' (Real.sqrt_nonneg _))

end

end Erdos287.DITail


namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem typeISecondTail_absolute_mono (ψ g : 𝓢(ℝ, ℂ)) {D : ℝ} (hD : 0 < D) (C : ℝ)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (Cs : Finset ℕ+) (B : ℕ+ → ℕ+ → ℤ → ℂ)
    {H K : ℕ} (hHK : H ≤ K) :
    (∑' h : {h : ℤ // K < h.natAbs}, ‖DIPoisson.blockFrequency ψ g D C Us Vs Ws Cs B h.val‖) ≤
      ∑' h : {h : ℤ // H < h.natAbs}, ‖DIPoisson.blockFrequency ψ g D C Us Vs Ws Cs B h.val‖ := by
  let e : {h : ℤ // K < h.natAbs} → {h : ℤ // H < h.natAbs} :=
    fun h ↦ ⟨h.val, lt_of_le_of_lt hHK h.property⟩
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : {h : ℤ // H < h.natAbs} ↦ z.val) hab
  have hs := DIPoisson.summable_norm_blockFrequency ψ g hD C Us Vs Ws Cs B
  exact (hs.subtype (fun h ↦ K < h.natAbs)).tsum_le_tsum_of_inj e he
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hs.subtype (fun h ↦ H < h.natAbs))

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeISecondTail_block_bound_at_M26 {N D C U V W₀ : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : 1 ≤ D) (hDn : D ≤ N) (hC : 1 ≤ C) (hCn : C ≤ N)
    (hU : 1 ≤ U) (hUn : U ≤ N) (hV : 1 ≤ V) (hVn : V ≤ N)
    (hW : 1 ≤ W₀) (hWn : W₀ ≤ N)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (Cs : Finset ℕ+)
    (hUs : ∀ u ∈ Us, (u : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, (v : ℝ) ≤ 2 * V) (hWs : (Ws.card : ℝ) ≤ 2 * W₀)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) (Hcut : ℕ) (hcut : DITail.height N V C D ≤ (Hcut : ℝ)) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs Ws Cs B - ∑ h ∈ DIPoisson.finiteFrequencies Hcut,
      DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs Ws Cs B h‖ ≤ N ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs Ws B) := by
  have hD0 : 0 < D := by linarith
  have hC0 : 0 < C := by linarith
  have habs : (∑' h : {h : ℤ // ⌊DITail.height N V C D⌋₊ < h.natAbs},
      ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
        D C Us Vs Ws Cs B h.val‖) ≤ N ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs Ws B) := by
    have hh := DITail.fixed_absolute_tail_bound hN hD hDn hC hCn hU hUn hV hVn hW hWn
      Us Vs (typeISecondTailCTrim C Cs) Ws hUs hVs (fun c hc ↦ (mem_filter.mp hc).2) hWs B
    apply le_trans ?_ hh
    apply le_of_eq
    apply tsum_congr
    intro h
    rw [typeISecondTail_blockFrequency_trim hC0]
  have hfloor : ⌊DITail.height N V C D⌋₊ ≤ Hcut := by
    have hheight := DITail.height_ge_two (X := N) (V := V) (C := C) (D := D)
      (one_lt_of_M26_quarter_le hN).le
    have hh : (⌊DITail.height N V C D⌋₊ : ℝ) ≤ (Hcut : ℝ) :=
      (Nat.floor_le (by linarith only [hheight])).trans hcut
    exact_mod_cast hh
  exact (DIPoisson.blockCount_truncation_norm_le _ _ hD0 C Us Vs Ws Cs B Hcut).trans
    ((typeISecondTail_absolute_mono _ _ hD0 C Us Vs Ws Cs B hfloor).trans habs)

def typeISecondNativeTailErrorAt (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    (D C : ℝ) (Hcut : ℕ) (u : ℕ+) (Vs Cs : Finset ℕ+) (Ws : Finset ℤ) : ℂ :=
  typeISecondSource (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    D C u Vs Ws Cs (typeISecondNativeB f d R₀ H₀ ξ R H F a b A) -
      ∑ h ∈ DIPoisson.finiteFrequencies Hcut,
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C {u} Vs Ws Cs (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w) h

theorem typeISecondNativeTailErrorAt_eq_tsum (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ)
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    {D : ℝ} (hD : 0 < D) (C : ℝ) (Hcut : ℕ) (u : ℕ+) (Vs Cs : Finset ℕ+) (Ws : Finset ℤ) :
    typeISecondNativeTailErrorAt f d R₀ H₀ ξ R H F a b A D C Hcut u Vs Cs Ws =
      ∑' h : {h : ℤ // Hcut < h.natAbs},
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
          D C {u} Vs Ws Cs (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w) h.val := by
  unfold typeISecondNativeTailErrorAt
  rw [typeISecondSource_eq_blockCount]
  exact DIPoisson.blockCount_truncation_error _ _ hD _ _ _ _ _ _ _

theorem typeISecondNativeTailErrorAt_sq_bound_M26 {N D C U V₀ W₀ : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hD : 1 ≤ D) (hDn : D ≤ N) (hC : 1 ≤ C) (hCn : C ≤ N)
    (hU : 1 ≤ U) (hUn : U ≤ N) (hV : 1 ≤ V₀) (hVn : V₀ ≤ N)
    (hW : 1 ≤ W₀) (hWn : W₀ ≤ N)
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (a b : ZMod F) (A : ℤ)
    (u : ℕ+) (hu : (u : ℝ) ≤ 2 * U) (Vs Cs : Finset ℕ+) (Ws : Finset ℤ)
    (hVs : ∀ v ∈ Vs, (v : ℝ) ≤ 2 * V₀)
    (hWcard : (Ws.card : ℝ) ≤ 2 * W₀) (hWs : ∀ w ∈ Ws, w ≠ 0)
    (Hcut : ℕ) (hcut : DITail.height N V₀ C D ≤ (Hcut : ℝ)) :
    ‖typeISecondNativeTailErrorAt f d R₀ H₀ ξ R H F a b A D C Hcut u Vs Cs Ws‖ ^ 2 ≤
      N ^ (-180 : ℝ) * typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b) A) A := by
  have hb := typeISecondTail_block_bound_at_M26 hN hD hDn hC hCn hU hUn hV hVn hW hWn
    {u} Vs Ws Cs (fun v hv ↦ by rcases mem_singleton.mp hv with rfl; exact hu) hVs hWcard
    (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w) Hcut hcut
  have hm := typeISecondNativeTail_coefficientMass_le f d R₀ H₀ ξ R H F a b A u Vs Ws hWs
  have hb' : ‖typeISecondNativeTailErrorAt f d R₀ H₀ ξ R H F a b A D C Hcut u Vs Cs Ws‖ ≤
      N ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass {u} Vs Ws
        (fun _ v w ↦ typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w)) := by
    simpa only [typeISecondNativeTailErrorAt, typeISecondSource_eq_blockCount, typeISecondNativeB] using hb
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb' 2
  rw [mul_pow, Real.sq_sqrt (DITail.coefficientMass_nonneg _ _ _ _)] at hh
  have hn : (N ^ (-90 : ℝ)) ^ (2 : ℕ) = N ^ (-180 : ℝ) := by
    rw [← Real.rpow_mul_natCast (pos_of_M26_quarter_le hN).le]; congr 1; norm_num
  rw [hn] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _))

end

end Erdos287.PairPrimeMoment
namespace Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M26

theorem typeISecondTail_rounded_height_in_main_window_M26 {N V C D : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hV : 0 ≤ V) (hC : 0 ≤ C) (hD : 0 < D) :
    3 * DITail.height N V C D ≤ N ^ (100 * typeISmoothingExponent) * max 1 (2 * V * C / D) := by
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hm : 30 * N ^ DITail.omega ≤ N ^ (100 * typeISmoothingExponent) := by
    apply le_trans _ (sourceTypeI_active_window_multiplier_M26 hN le_rfl).1
    have hp : N ^ DITail.omega ≤ N ^ (3 * typeISmoothingExponent) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega, typeISmoothingExponent])
    nlinarith only [hp, Real.rpow_nonneg (pos_of_M26_quarter_le hN).le (3 * typeISmoothingExponent)]
  have hmax : max 1 (V * C / D) ≤ max 1 (2 * V * C / D) := by
    apply max_le_max_left
    rw [show 2 * V * C / D = 2 * (V * C / D) by ring]
    linarith only [div_nonneg (mul_nonneg hV hC) hD.le]
  calc
    _ = (30 * N ^ DITail.omega) * max 1 (V * C / D) := by unfold DITail.height; ring
    _ ≤ _ := mul_le_mul hm hmax (by positivity) (by positivity)

end Erdos287.PairPrimeMoment

#print axioms Erdos287.PairPrimeMoment.typeISecondNativeTailError_eq_tsum
#print axioms Erdos287.PairPrimeMoment.typeISecondNativeTailError_sq_bound_M26
#print axioms Erdos287.PairPrimeMoment.typeISecondTail_height_in_main_window_M26
#print axioms Erdos287.PairPrimeMoment.typeISecondGammaTailEnergy_small_M26
#print axioms Erdos287.PairPrimeMoment.typeISecondGammaTailEnergy_large_M26
#print axioms Erdos287.PairPrimeMoment.typeISecondGammaTailError_eq
#print axioms Erdos287.PairPrimeMoment.typeISecondGammaTailError_cauchy
#print axioms Erdos287.DITail.fixed_absolute_tail_bound
#print axioms Erdos287.PairPrimeMoment.typeISecondTail_absolute_mono
#print axioms Erdos287.PairPrimeMoment.typeISecondTail_block_bound_at_M26
#print axioms Erdos287.PairPrimeMoment.typeISecondNativeTailErrorAt_eq_tsum
#print axioms Erdos287.PairPrimeMoment.typeISecondNativeTailErrorAt_sq_bound_M26
#print axioms Erdos287.PairPrimeMoment.typeISecondTail_rounded_height_in_main_window_M26
