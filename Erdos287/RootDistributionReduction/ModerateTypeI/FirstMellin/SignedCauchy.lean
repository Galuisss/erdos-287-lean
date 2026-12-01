import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedRows
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FourierUnitMasks

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order actualFirstFourierAtom
  actualFirstFourierRootClassRow actualFirstFourierRootAtom typeIFirstPrincipalFourierRow
  typeIFirstGammaModulus gammaBeyondBVAuxCarrier actualAuxiliaryRootMass
  preSieveModulus preSieveCutoff retainedRootCoefficient retainedAuxiliaryRoots

 def actualFirstFourierSignedRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (d c aux v : ℕ) (ε : ℤ) (M τ : ℝ) (R H : Finset ℕ) : ℂ :=
  ∑ r ∈ R, ∑ h ∈ H, actualFirstFourierAtom A e N hN f DICutoff.order M τ (d * c) aux (d * r) v (ε * h)

 theorem actualFirstFourierSignedRow_good_filter {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (d c aux v : ℕ) (ε : ℤ) (M τ : ℝ) (R H : Finset ℕ) :
    actualFirstFourierSignedRow A e N hN f d c aux v ε M τ R H =
      actualFirstFourierSignedRow A e N hN f d c aux v ε M τ
        (R.filter (fun r ↦ actualPoissonLabelGood A e N (d * c) aux (d * r))) H := by
  classical
  unfold actualFirstFourierSignedRow
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr hn
  have hg : ¬actualPoissonLabelGood A e N (d * c) aux (d * r) := fun hg ↦ hn (mem_filter.mpr ⟨hr, hg⟩)
  apply sum_eq_zero
  intro h hh
  exact actualFirstFourierAtom_bad A e N hN f DICutoff.order M τ (d * c) aux (d * r) v (ε * h) hg

 theorem actualFirstFourierSignedRow_good_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux)]
    (f : ArithmeticFunction ℂ) (d c v : ℕ) (hd : 0 < d) (hc : 0 < c) (ε : ℤ)
    (M τ R₀ H₀ C₀ : ℝ) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀)
    (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r ∧ actualPoissonLabelGood A e N (d * c) aux (d * r)) :
    let F := A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux
    actualFirstFourierSignedRow A e N hN f d c aux v ε M τ R H =
      if v.Coprime F then
        ((M / ((F : ℝ) * d ^ 2 * R₀ * c) : ℝ) : ℂ) *
          actualFirstFourierRootClassRow A e N hN auxBlock mainBlock aux ha f d c v ε R₀ H₀ C₀ τ
            ((ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀)) R H
      else 0 := by
  classical
  intro F
  unfold actualFirstFourierSignedRow
  have he : (∑ r ∈ R, ∑ h ∈ H, actualFirstFourierAtom A e N hN f DICutoff.order M τ (d * c) aux (d * r) v (ε * h)) =
      ∑ r ∈ R, ∑ h ∈ H, if v.Coprime F then
        ((M / ((F : ℝ) * d ^ 2 * R₀ * c) : ℝ) : ℂ) *
          actualFirstFourierRootAtom A e N hN auxBlock mainBlock aux ha f d c v r h ε R₀ H₀ C₀ τ
            ((ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀)) else 0 := by
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro h hh
    exact actualFirstFourierAtom_scaled_good A e N hN auxBlock mainBlock aux ha f d c v r h hd hc
      (hR r hr).1 (hR r hr).2 ε M τ R₀ H₀ C₀ hR₀ hH₀ hC₀
  rw [he]
  by_cases hv : v.Coprime F
  · simp only [ite_eq_left hv, mul_sum]
    rw [actualFirstFourierRootClassRow_eq_atoms, mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [mul_sum]
  · simp only [ite_eq_right hv, sum_const_zero]

 theorem actualFirstFourierSignedRow_native_cauchy_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) (aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux.val)]
    (f : ArithmeticFunction ℂ) (d c v : ℕ) (hd : 0 < d) (hc : 0 < c) (ε : ℤ)
    (M τ R₀ H₀ C₀ : ℝ) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀)
    (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r) :
    let F := A.primeSlopes (e (.inl 0)) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux.val
    let a := (ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀)
    ‖actualFirstFourierSignedRow A e N hN f d c aux.val v ε M τ R H‖ ^ 2 ≤
      (M / ((F : ℝ) * d ^ 2 * R₀ * c)) ^ 2 *
        (N ^ (1 / (10 : ℝ) ^ 18) * actualAuxiliaryRootMass A e N hN aux.val *
          ((F : ℝ) * (min F H.card : ℕ)) *
            ∑ α : ZMod F, ∑ β : ZMod F,
              ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c
                (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
                (A.primeSlopes (e (.inl 1)) * F * v)‖ ^ 2) := by
  classical
  intro F a
  let Rg := R.filter (fun r ↦ actualPoissonLabelGood A e N (d * c) aux.val (d * r))
  have hRg : ∀ r ∈ Rg, 0 < r ∧ actualPoissonLabelGood A e N (d * c) aux.val (d * r) :=
    fun r hr ↦ ⟨hR r (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  rw [actualFirstFourierSignedRow_good_filter A e N hN f d c aux.val v ε M τ R H]
  rw [actualFirstFourierSignedRow_good_eq A e N hN auxBlock mainBlock aux.val aux.property f d c v hd hc ε
    M τ R₀ H₀ C₀ hR₀ hH₀ hC₀ Rg H hRg]
  have hm := actualAuxiliaryRootMass_nonneg A e N hN aux.val
  have hN0 := pos_of_M26_quarter_le hN
  by_cases hv : v.Coprime F
  · rw [ite_eq_left hv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hh := actualFirstFourierRootClassRow_cauchy_M26 A e N hN auxBlock mainBlock aux.val aux.property
      f d c v ε R₀ H₀ C₀ τ a Rg H
    have hf (α β : ZMod F) :
        typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a Rg H F α β c
          (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
          (A.primeSlopes (e (.inl 1)) * F * v) =
        typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c
          (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
          (A.primeSlopes (e (.inl 1)) * F * v) := by
      have h := typeIFirstPrincipalFourierRow_actualGood_filter A e N hN auxBlock mainBlock aux
        f d c v hd hc (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
        R₀ H₀ C₀ τ a R H hR F α β
      rwa [typeISecondGammaUnit_eq_canonical A e N hN auxBlock mainBlock aux] at h
    have hs : (∑ α : ZMod F, ∑ β : ZMod F,
        ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a Rg H F α β c
          (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
          (A.primeSlopes (e (.inl 1)) * F * v)‖ ^ 2) =
        ∑ α : ZMod F, ∑ β : ZMod F,
          ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ τ a R H F α β c
            (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
            (A.primeSlopes (e (.inl 1)) * F * v)‖ ^ 2 := by
      apply sum_congr rfl
      intro α hα
      apply sum_congr rfl
      intro β hβ
      exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hf α β)
    have hh' := hh.trans_eq (congrArg
      (fun G : ℝ ↦ N ^ (1 / (10 : ℝ) ^ 18) * actualAuxiliaryRootMass A e N hN aux.val *
        ((F : ℝ) * (min F H.card : ℕ)) * G) hs)
    exact mul_le_mul_of_nonneg_left hh' (sq_nonneg _)
  · rw [ite_eq_right hv, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    positivity

end

end Erdos287.PairPrimeMoment
