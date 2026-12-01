import Erdos287.RootDistributionReduction.PrefixZeroMode.PhysicalClassMax
import Erdos287.RootDistributionReduction.PrefixZeroMode.ActualMovingZero
import Erdos287.RootDistributionReduction.PrefixZeroMode.RootDivisorMass

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical

theorem sum_sigma_root_pair_weights {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (C : ∀ i, κ i → ℝ) (F : ι → ι → ℝ) :
    (∑ i : (Σ d, κ d), ∑ j : (Σ d, κ d), C i.1 i.2 * C j.1 j.2 * F i.1 j.1) =
      ∑ d, ∑ e, (∑ a, C d a) * (∑ b, C e b) * F d e := by
  simp only [Fintype.sum_sigma]
  conv_lhs => arg 2; ext d; rw [sum_comm]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  exact sum_comm

attribute [local irreducible] sieveDimension M26 DICutoff.order

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualDensityLabelModulus (d : ActualDensityLabel A e N S T short) : ℕ :=
  A.primeSlopes (e (.inl 0)) *
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * d.val.1 * (d.val.2 * short))

theorem actualDensityLabelModulus_pos (d : ActualDensityLabel A e N S T short) :
    0 < actualDensityLabelModulus d := by
  have h := actualDensityLabel_good d
  exact canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1

theorem actualDensityWeight_root_sum_le (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (J : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (d : ActualDensityLabel A e N S T short) :
    (∑ a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1}, ‖actualDensityWeight hN f ⟨d, a⟩‖) ≤
      (d.val.1.divisors.card : ℝ) ^ (sieveDimension + 2) * (d.val.2.divisors.card : ℝ) ^ J := by
  have h := actualDensityLabel_good d
  have hh := actual_retainedRootWFWeight_l1_divisor_le A (preSieveCutoff sieveDimension) e
    (one_lt_of_M26_quarter_le hN) f J hf d.val.1 d.val.2 h.1 h.2.1
  rw [finset_sum_eq_subtype_sum] at hh
  exact hh

def actualZeroLabelEnvelope (rPhi r Mshort J : ℕ) (M w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) : ℝ :=
  ∑ d : ActualDensityLabel A e N S T short, ∑ f : ActualDensityLabel A e N S T short,
    ((d.val.1.divisors.card : ℝ) ^ (sieveDimension + 2) * (d.val.2.divisors.card : ℝ) ^ J) *
      ((f.val.1.divisors.card : ℝ) ^ (sieveDimension + 2) * (f.val.2.divisors.card : ℝ) ^ J) *
        ((M / (Nat.lcm (actualDensityLabelModulus d) (actualDensityLabelModulus f) : ℝ)) *
          physicalProductRatioClassMax rPhi r Mshort w L R w L R M
            (hbRawShortColumn U j a box selection) (hbRawShortColumn U j a box selection)
            (actualDensityLabelModulus d) (actualDensityLabelModulus f))

/-- The original signed physical zero term is bounded by its genuine positive
auxiliary/WF label moment. Both root classes and both root-weight sums are paid internally. -/
theorem actualProductWindowUnitZero_le_label_envelope
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (J : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (rPhi r Mshort : ℕ) {M : ℝ} (hM : 0 ≤ M) (w L R : ℝ)
    (U j a : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    ‖actualProductWindowUnitZero (A := A) (e := e) (S := S) (T := T) (short := short)
      hN f rPhi r M w L R (Icc 1 Mshort) (hbRawShortColumn U j a box selection)‖ ≤
      actualZeroLabelEnvelope (A := A) (e := e) (N := N) (S := S) (T := T) (short := short)
        rPhi r Mshort J M w L R U j a box selection := by
  let C := fun (d : ActualDensityLabel A e N S T short)
    (a : {a // a ∈ retainedAuxiliaryRoots A e d.val.1}) ↦ ‖actualDensityWeight hN f ⟨d, a⟩‖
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
    _ ≤ ∑ i : ActualDensityRoot A e N S T short, ∑ j : ActualDensityRoot A e N S T short,
        C i.1 i.2 * C j.1 j.2 * E i.1 j.1 := by
      unfold actualProductWindowUnitZero
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro z hz
      have hratio : 0 ≤ M / (Nat.lcm (actualDensityModulus i) (actualDensityModulus z) : ℝ) := by positivity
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
        dsimp only [C, E, actualDensityModulus, actualDensityLabelModulus]
        ring)
    _ = ∑ d : ActualDensityLabel A e N S T short, ∑ f : ActualDensityLabel A e N S T short,
        (∑ a, C d a) * (∑ b, C f b) * E d f := sum_sigma_root_pair_weights C E
    _ ≤ _ := by
      unfold actualZeroLabelEnvelope
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (actualDensityWeight_root_sum_le hN f J hf d) (actualDensityWeight_root_sum_le hN f J hf g)
          (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)) (hE d g)

end

end Erdos287.PairPrimeMoment
