import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualZeroEnvelope

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualWeightedProductWindowUnitZero (C : ActualDensityRoot A e N S T short → ℂ)
    (rPhi r : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
    C i * star (C z) * (M / (Nat.lcm (actualDensityModulus i) (actualDensityModulus z) : ℝ) : ℂ) *
      ∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * movingUnitRatioError r w L R w L R (M * x)
        (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
        (actualDensityResidue_coprime i) (actualDensityResidue_coprime z) V V β β

theorem actualWeightedProductWindowUnitZero_le_label_envelope
    (C : ActualDensityRoot A e N S T short → ℂ) (J : ℕ)
    (hC : ∀ d : ActualDensityLabel A e N S T short,
      (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1}, ‖C ⟨d, a⟩‖) ≤
        (d.val.1.divisors.card : ℝ) ^ (sieveDimension + 2) * (d.val.2.divisors.card : ℝ) ^ J)
    (rPhi r Mshort : ℕ) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    ‖actualWeightedProductWindowUnitZero C rPhi r M w L R (Icc 1 Mshort)
      (hbRawShortColumn U j a box selection)‖ ≤
      actualZeroLabelEnvelope (A := A) (e := e) (N := N) (S := S) (T := T) (short := short)
        rPhi r Mshort J M w L R U j a box selection := by
  let W := fun (d : ActualDensityLabel A e N S T short)
    (a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1}) ↦ ‖C ⟨d, a⟩‖
  let E := fun d f : ActualDensityLabel A e N S T short ↦
    (M / (Nat.lcm (actualDensityLabelModulus d) (actualDensityLabelModulus f) : ℝ)) *
      physicalProductRatioClassMax rPhi r Mshort w L R w L R M
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
        (actualDensityLabelModulus d) (actualDensityLabelModulus f)
  have hE (d f : ActualDensityLabel A e N S T short) : 0 ≤ E d f :=
    mul_nonneg (div_nonneg hM (Nat.cast_nonneg _))
      (physicalProductRatioClassMax_nonneg rPhi r Mshort w L R w L R M
        (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
        (actualDensityLabelModulus d) (actualDensityLabelModulus f) (actualDensityLabelModulus_pos f))
  calc
    _ ≤ ∑ i : ActualDensityRoot A e N S T short, ∑ z : ActualDensityRoot A e N S T short,
        W i.1 i.2 * W z.1 z.2 * E i.1 z.1 := by
      unfold actualWeightedProductWindowUnitZero
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro z hz
      have hscalar : ‖(M : ℂ) / ((Nat.lcm (actualDensityModulus i) (actualDensityModulus z) : ℝ) : ℂ)‖ =
          M / (Nat.lcm (actualDensityModulus i) (actualDensityModulus z) : ℝ) := by
        simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hM,
          Real.norm_of_nonneg (Nat.cast_nonneg (Nat.lcm (actualDensityModulus i) (actualDensityModulus z)))]
      simp only [norm_mul, norm_star]
      rw [hscalar]
      have he : (∫ x : ℝ, (DICutoff.phi rPhi x : ℂ) * movingUnitRatioError r w L R w L R (M * x)
          (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
          (actualDensityResidue_coprime i) (actualDensityResidue_coprime z)
          (Icc 1 Mshort) (Icc 1 Mshort) (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)) =
          physicalProductRatioError rPhi r Mshort w L R w L R M
            (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
            (actualDensityModulus i) (actualDensityModulus z)
            (rootRatioClass _ _ _ ((actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
              ((actualDensityResidue_coprime z).of_dvd_right (Nat.gcd_dvd_right _ _))) := by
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
        (actualDensityModulus i) (actualDensityModulus z) (actualDensityLabelModulus_pos z.1)
        (rootRatioClass _ _ _ ((actualDensityResidue_coprime i).of_dvd_right (Nat.gcd_dvd_left _ _))
          ((actualDensityResidue_coprime z).of_dvd_right (Nat.gcd_dvd_right _ _)))
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by
        dsimp only [W, E, actualDensityModulus, actualDensityLabelModulus]
        ring)
    _ = ∑ d : ActualDensityLabel A e N S T short, ∑ f : ActualDensityLabel A e N S T short,
        (∑ a, W d a) * (∑ b, W f b) * E d f := sum_sigma_root_pair_weights W E
    _ ≤ _ := by
      unfold actualZeroLabelEnvelope
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro f hf
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hC d) (hC f) (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)) (hE d f)

def actualPairCarrierRootWeight (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i : ActualDensityRoot A e N S T short) : ℂ :=
  if (i.1.val.2 * short, i.1.val.1) ∈ P then actualDensityWeight hN f i else 0

def actualPairCarrierUnitZero (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (rPhi r : ℕ) (M w L R : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) : ℂ :=
  actualWeightedProductWindowUnitZero (A := A) (e := e) (S := S) (T := T) (short := short)
    (actualPairCarrierRootWeight P hN f) rPhi r M w L R V β

theorem actualPairCarrierUnitZero_le_label_envelope (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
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
      ‖actualDensityWeight hN f ⟨d, a⟩‖ by
    unfold actualPairCarrierRootWeight
    split_ifs
    · exact le_rfl
    · simp only [norm_zero]; exact norm_nonneg _)).trans
  exact actualDensityWeight_root_sum_le hN f J hf d

end

end Erdos287.PairPrimeMoment
