import Erdos287.RootDistributionReduction.ModerateTypeI.DyadicBV

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients Erdos287.BombieriVinogradov
open _root_.BombieriVinogradov.WeightedBombieriVinogradov

theorem unitMangoldtPrefix_eq_sum_units (q T : ℕ) [NeZero q] :
    unitMangoldtPrefix q T = ∑ a : (ZMod q)ˣ, psiProgression T q (a : ZMod q) := by
  classical
  unfold unitMangoldtPrefix psiProgression
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  by_cases hu : IsUnit (m : ZMod q)
  · have hunit := hu
    obtain ⟨u, hueq⟩ := hu
    have he (a : (ZMod q)ˣ) : (a : ZMod q) = (m : ZMod q) ↔ a = u :=
      ⟨fun h ↦ Units.val_injective (h.trans hueq.symm), fun h ↦ h ▸ hueq⟩
    simp only [ite_eq_left hunit, he]
    simp
  · rw [ite_eq_right hu]
    symm
    apply sum_eq_zero
    intro a ha
    split_ifs with he
    · exact (hu (he ▸ a.isUnit)).elim
    · rfl

theorem unitMangoldtPrefix_mean_error_BV (q T : ℕ) [NeZero q] :
    |(unitMangoldtPrefix q T - (T : ℝ)) / (q.totient : ℝ)| ≤
      progressionDiscrepancy T q := by
  classical
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have he : unitMangoldtPrefix q T - (T : ℝ) =
      ∑ a : (ZMod q)ˣ, (psiProgression T q (a : ZMod q) - (T : ℝ) / q.totient) := by
    rw [sum_sub_distrib, ← unitMangoldtPrefix_eq_sum_units, sum_const, card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul]
    field_simp
  rw [abs_div, abs_of_pos hφ]
  apply (div_le_iff₀ hφ).mpr
  rw [he]
  calc
    _ ≤ ∑ _a : (ZMod q)ˣ, progressionDiscrepancy T q := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro a ha
      simpa only [Nat.floor_natCast] using WeightedBV.residue_error_le_discrepancy (T : ℝ) q a
    _ = _ := by rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]; ring

theorem rootUnitMangoldtWindow_BV_bound (q c L R : ℕ) [NeZero q]
    (hc : c.Coprime q) (hLR : L ≤ R) :
    |rootUnitMangoldtWindow q c L R| ≤
      2 * (progressionDiscrepancy L q + progressionDiscrepancy R q) := by
  classical
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hres (T : ℕ) : |psiProgression T q (c : ZMod q) - (T : ℝ) / q.totient| ≤
      progressionDiscrepancy T q := by
    simpa only [Nat.floor_natCast, ZMod.coe_unitOfCoprime] using
      WeightedBV.residue_error_le_discrepancy (T : ℝ) q (ZMod.unitOfCoprime c hc)
  have hraw : |(∑ m ∈ Ioc L R, if (c : ZMod q) = (m : ZMod q) then
      (ArithmeticFunction.vonMangoldt m : ℝ) else 0) - ((R : ℝ) - L) / q.totient| ≤
      progressionDiscrepancy L q + progressionDiscrepancy R q := by
    rw [← psiProgression_sub_eq_Ioc _ _ hLR]
    have he (a b T U f : ℝ) : (a - b) - (T - U) / f = (a - T / f) - (b - U / f) := by ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add (hres R) (hres L)).trans_eq (by ring))
  have hmean : |(unitMangoldtWindow q L R - ((R : ℝ) - L)) / q.totient| ≤
      progressionDiscrepancy L q + progressionDiscrepancy R q := by
    rw [unitMangoldtWindow_eq_sub q hLR]
    have he (a b T U f : ℝ) : (a - b - (T - U)) / f = (a - T) / f - (b - U) / f := by ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add (unitMangoldtPrefix_mean_error_BV q R)
      (unitMangoldtPrefix_mean_error_BV q L)).trans_eq (by ring))
  have he := rootMangoldtWindow_unit_center q c L R
  have halg : rootUnitMangoldtWindow q c L R =
      ((∑ m ∈ Ioc L R, if (c : ZMod q) = (m : ZMod q) then
        (ArithmeticFunction.vonMangoldt m : ℝ) else 0) - ((R : ℝ) - L) / q.totient) -
          (unitMangoldtWindow q L R - ((R : ℝ) - L)) / q.totient := by linarith only [he]
  rw [halg]
  exact (abs_sub _ _).trans ((add_le_add hraw hmean).trans_eq (by ring))

attribute [local irreducible] sieveDimension M26

theorem actualCanonicalUnitRootWindow_BV_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux L R : ℕ)
    (hq : 0 < q) (haux : 0 < aux) (hLR : L ≤ R) :
    |actualCanonicalUnitRootWindow A e N hN q aux L R| ≤
      actualAuxiliaryRootMass A e N hN aux *
        (2 * (progressionDiscrepancy L (combinedBVModulus A e (q, aux)) +
          progressionDiscrepancy R (combinedBVModulus A e (q, aux)))) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hQ : 0 < combinedBVModulus A e (q, aux) := by
    rw [combinedBVModulus_eq_canonical]
    exact canonical_prime_modulus_pos A _ e haux hq
  letI : NeZero (combinedBVModulus A e (q, aux)) := ⟨hQ.ne'⟩
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · let Q := A.primeSlopes (e (.inl 0)) *
      (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux * q)
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A _ e
      (Nat.pos_of_ne_zero h.1.ne_zero) hq).ne'⟩
    rw [actualCanonicalUnitRootWindow, dite_eq_left h, actualAuxiliaryRootMass, dite_eq_left h.2.1,
      combinedBVModulus_eq_canonical]
    unfold canonicalUnitRootWindow
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a ha
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact rootUnitMangoldtWindow_BV_bound Q _ L R
      (canonicalPrimeResidue_coprime A _ e aux q a h.2.1
        (by simpa only [mul_one] using h.2.2.2.2.1)
        (by simpa only [mul_one] using h.2.2.2.2.2) ha) hLR
  · rw [actualCanonicalUnitRootWindow, dite_eq_right h, abs_zero]
    exact mul_nonneg (actualAuxiliaryRootMass_nonneg A e N hN _)
      (mul_nonneg (by norm_num) (add_nonneg (WeightedBV.progressionDiscrepancy_nonneg _ _)
        (WeightedBV.progressionDiscrepancy_nonneg _ _)))

end

end Erdos287.PairPrimeMoment
