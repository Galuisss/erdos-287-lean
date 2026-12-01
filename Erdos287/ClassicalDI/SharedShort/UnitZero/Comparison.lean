import Erdos287.ClassicalDI.SharedShort.FirstCauchy
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroBox

namespace Erdos287.ClassicalDI.SharedShort.UnitZero
noncomputable section
open Finset MeasureTheory PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualDensityLabelModulus (d : Dispersion.ActualDensityLabel A e N S T short) : ℕ :=
  A.primeSlopes (e (.inl 0)) *
    (SieveModel.modulus A * d.val.1 * (d.val.2 * short))

theorem actualDensityLabelModulus_pos (d : Dispersion.ActualDensityLabel A e N S T short) :
    0 < actualDensityLabelModulus d := by
  have h := Dispersion.actualDensityLabel_good d
  exact canonical_prime_modulus_pos A SieveModel.preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1

theorem actualDensityWeight_root_sum_le (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (J : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (d : Dispersion.ActualDensityLabel A e N S T short) :
    (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1}, ‖Dispersion.actualDensityWeight hN f ⟨d, a⟩‖) ≤
      (d.val.1.divisors.card : ℝ) ^ (sieveDimension + 2) * (d.val.2.divisors.card : ℝ) ^ J := by
  have h := Dispersion.actualDensityLabel_good d
  have hh := retainedRootWFWeight_l1_divisor_le A SieveModel.preCutoff e
    (SieveModel.markedCoefficients e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
    (Dispersion.abs_markedCoefficients_le_one e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
    f J hf d.val.1 d.val.2 h.1 h.2.1
  rw [finset_sum_eq_subtype_sum] at hh
  exact hh

def actualZeroLabelEnvelope (rPhi r Mshort J : ℕ) (M w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) : ℝ :=
  ∑ d : Dispersion.ActualDensityLabel A e N S T short, ∑ f : Dispersion.ActualDensityLabel A e N S T short,
    ((d.val.1.divisors.card : ℝ) ^ (sieveDimension + 2) * (d.val.2.divisors.card : ℝ) ^ J) *
      ((f.val.1.divisors.card : ℝ) ^ (sieveDimension + 2) * (f.val.2.divisors.card : ℝ) ^ J) *
        ((M / (Nat.lcm (actualDensityLabelModulus d) (actualDensityLabelModulus f) : ℝ)) *
          physicalProductRatioClassMax rPhi r Mshort w L R w L R M
            (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
            (actualDensityLabelModulus d) (actualDensityLabelModulus f))

theorem actualWeightedProductWindowUnitZero_le_label_envelope
    (C : Dispersion.ActualDensityRoot A e N S T short → ℂ) (J : ℕ)
    (hC : ∀ d : Dispersion.ActualDensityLabel A e N S T short,
      (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1}, ‖C ⟨d, a⟩‖) ≤
        (d.val.1.divisors.card : ℝ) ^ (sieveDimension + 2) * (d.val.2.divisors.card : ℝ) ^ J)
    (rPhi r Mshort : ℕ) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    ‖actualWeightedProductWindowUnitZero C rPhi r M w L R (Icc 1 Mshort)
      (hbRawShortColumn U j a box selection)‖ ≤
      actualZeroLabelEnvelope (A := A) (e := e) (N := N) (S := S) (T := T) (short := short)
        rPhi r Mshort J M w L R U j a box selection := by
  let W := fun (d : Dispersion.ActualDensityLabel A e N S T short)
    (a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1}) ↦ ‖C ⟨d, a⟩‖
  let E := fun d f : Dispersion.ActualDensityLabel A e N S T short ↦
    (M / (Nat.lcm (actualDensityLabelModulus d) (actualDensityLabelModulus f) : ℝ)) *
      physicalProductRatioClassMax rPhi r Mshort w L R w L R M
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
        (actualDensityLabelModulus d) (actualDensityLabelModulus f)
  have hE (d f : Dispersion.ActualDensityLabel A e N S T short) : 0 ≤ E d f :=
    mul_nonneg (div_nonneg hM (Nat.cast_nonneg _))
      (physicalProductRatioClassMax_nonneg rPhi r Mshort w L R w L R M
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
        (actualDensityLabelModulus d) (actualDensityLabelModulus f) (actualDensityLabelModulus_pos f))
  calc
    _ ≤ ∑ i : Dispersion.ActualDensityRoot A e N S T short, ∑ z : Dispersion.ActualDensityRoot A e N S T short,
        W i.1 i.2 * W z.1 z.2 * E i.1 z.1 := by
      unfold actualWeightedProductWindowUnitZero
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro z hz
      have hscalar : ‖(M : ℂ) / ((Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ) : ℂ)‖ =
          M / (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) : ℝ) := by
        simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hM,
          Real.norm_of_nonneg (Nat.cast_nonneg (Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)))]
      simp only [norm_mul, norm_star]
      rw [hscalar]
      have he : (∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * movingUnitRatioError r w L R w L R (M * x)
          (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z)
          (Dispersion.actualDensityResidue_coprime i) (Dispersion.actualDensityResidue_coprime z)
          (Icc 1 Mshort) (Icc 1 Mshort) (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)) =
          physicalProductRatioError rPhi r Mshort w L R w L R M
            (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
            (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
            (rootRatioClass _ _ _ ((Dispersion.actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
              ((Dispersion.actualDensityResidue_coprime z).of_dvd_right (Nat.gcd_dvd_right _ _))) := by
        have hstar (u : ℝ) : (fun n ↦ star (smoothProductWindowCoefficient r w L R u
            (hbRawShortColumn U j a box selection) n)) =
            smoothProductWindowCoefficient r w L R u (hbRawShortColumn U j a box selection) := by
          funext n
          simp only [smoothProductWindowCoefficient, hbRawShortColumn, star_mul,
            Complex.star_def, Complex.conj_ofReal, mul_comm]
        unfold movingUnitRatioError physicalProductRatioError
        simp_rw [hstar]
      rw [he]
      have hh := norm_physicalProductRatioError_le_max rPhi r Mshort w L R w L R M
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
        (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (actualDensityLabelModulus_pos z.1)
        (rootRatioClass _ _ _ ((Dispersion.actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
          ((Dispersion.actualDensityResidue_coprime z).of_dvd_right (Nat.gcd_dvd_right _ _)))
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by
        dsimp only [W, E, Dispersion.actualDensityModulus, actualDensityLabelModulus]
        ring)
    _ = ∑ d : Dispersion.ActualDensityLabel A e N S T short, ∑ f : Dispersion.ActualDensityLabel A e N S T short,
        (∑ a, W d a) * (∑ b, W f b) * E d f := sum_sigma_root_pair_weights W E
    _ ≤ _ := by
      unfold actualZeroLabelEnvelope
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro f hf
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hC d) (hC f) (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)) (hE d f)

theorem actualPairCarrierUnitZero_le_label_envelope (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (J : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (rPhi r Mshort : ℕ) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    ‖actualPairCarrierUnitZero (A := A) (e := e) (S := S) (T := T) (short := short)
      P hN f rPhi r M w L R (Icc 1 Mshort) (hbRawShortColumn U j a box selection)‖ ≤
      actualZeroLabelEnvelope (A := A) (e := e) (N := N) (S := S) (T := T) (short := short)
        rPhi r Mshort J M w L R U j a box selection := by
  apply actualWeightedProductWindowUnitZero_le_label_envelope _ J _ rPhi r Mshort hM w L R U j a box selection
  intro d
  apply (sum_le_sum (fun a ha ↦ show ‖actualPairCarrierRootWeight P hN f ⟨d, a⟩‖ ≤
      ‖Dispersion.actualDensityWeight hN f ⟨d, a⟩‖ by
    unfold actualPairCarrierRootWeight
    split_ifs
    · exact le_rfl
    · simp only [norm_zero]; exact norm_nonneg _)).trans
  exact actualDensityWeight_root_sum_le hN f J hf d
theorem actualDensityLabels_subset_box (Amax Rmax : ℕ)
    (hS : ∀ a ∈ S, a ≤ Amax) (hT : ∀ t ∈ T, t ≤ Rmax) :
    Dispersion.actualDensityLabels A e N S T short ⊆ (Icc 1 Amax) ×ˢ (Icc 1 Rmax) := by
  intro p hp
  have hm := mem_filter.mp hp
  have hmem := mem_product.mp hm.1
  have hgood := hm.2
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hgood.1.ne_zero, hS p.1 hmem.1⟩,
    mem_Icc.mpr ⟨(Nat.pos_of_mul_pos_right hgood.2.2.2.1), hT p.2 hmem.2⟩⟩

theorem actualDensityLabelModulus_eq_fixed (d : Dispersion.ActualDensityLabel A e N S T short) :
    actualDensityLabelModulus d =
      (Dispersion.zeroModeFixedModulus A (e (.inl 0)) * short) * d.val.1 * d.val.2 := by
  dsimp only [actualDensityLabelModulus, Dispersion.zeroModeFixedModulus]
  ring

theorem actualZeroLabelEnvelope_le_box (Amax Rmax : ℕ)
    (hS : ∀ a ∈ S, a ≤ Amax) (hT : ∀ t ∈ T, t ≤ Rmax) (hshort : 0 < short)
    (rPhi r Mshort J : ℕ) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    actualZeroLabelEnvelope (A := A) (e := e) (N := N) (S := S) (T := T) (short := short)
      rPhi r Mshort J M w L R U j a box selection ≤
      ∑ a₁ ∈ Icc 1 Amax, ∑ a₂ ∈ Icc 1 Amax, ∑ r₂ ∈ Icc 1 Rmax, ∑ r₁ ∈ Icc 1 Rmax,
        zeroModeLabelPairKernel (Dispersion.zeroModeFixedModulus A (e (.inl 0)) * short)
          (sieveDimension + 2) J rPhi r Mshort M w L R (hbRawShortColumn U j a box selection)
          (a₁, r₁) (a₂, r₂) := by
  let K := zeroModeLabelPairKernel (Dispersion.zeroModeFixedModulus A (e (.inl 0)) * short)
    (sieveDimension + 2) J rPhi r Mshort M w L R (hbRawShortColumn U j a box selection)
  have he : actualZeroLabelEnvelope (A := A) (e := e) (N := N) (S := S) (T := T) (short := short)
      rPhi r Mshort J M w L R U j a box selection =
      ∑ p ∈ Dispersion.actualDensityLabels A e N S T short, ∑ q ∈ Dispersion.actualDensityLabels A e N S T short, K p q := by
    rw [finset_pair_sum_eq_subtype_sum]
    unfold actualZeroLabelEnvelope
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    simp only [K, zeroModeLabelPairKernel, actualDensityLabelModulus_eq_fixed]
  rw [he]
  have hh := nonnegative_pair_sum_subset _ _
    (actualDensityLabels_subset_box (A := A) (e := e) (N := N) (short := short) Amax Rmax hS hT) K
    (fun p hp q hq ↦ zeroModeLabelPairKernel_nonneg _ _ _ _ _ _
      (Nat.mul_pos (Dispersion.zeroModeFixedModulus_pos A _) hshort) hM w L R _ p q
      (mem_Icc.mp (mem_product.mp hq).1).1 (mem_Icc.mp (mem_product.mp hq).2).1)
  apply hh.trans_eq
  simp only [sum_product]
  apply sum_congr rfl
  intro a₁ ha₁
  rw [sum_comm]
  apply sum_congr rfl
  intro a₂ ha₂
  rw [sum_comm]

end
end Erdos287.ClassicalDI.SharedShort.UnitZero
