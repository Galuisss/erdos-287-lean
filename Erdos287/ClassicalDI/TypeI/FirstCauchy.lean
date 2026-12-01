import Erdos287.ClassicalDI.TypeI.FirstSource
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CanonicalRootAtom
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CanonicalRootScaled
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FourierUnitMasks

namespace Erdos287.ClassicalDI.TypeI

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  DICutoff.order

abbrev firstFixedModulus {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (aux : ℕ) : ℕ :=
  A.primeSlopes (e (.inl 0)) * preSieveModulus preCutoff A.modulus * aux

def actualFirstRootMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (aux : ℕ)
    (haux : aux.Coprime (modulus A)) : ℝ :=
  ∑ a ∈ retainedAuxiliaryRoots A e aux,
    |retainedRootCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) aux a haux|

def actualFirstFourierAtom {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M twist : ℝ) (short aux r v : ℕ) (h : ℤ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r
    (fun q _ c => (q : ℂ)⁻¹ * (M : ℂ) *
      (𝓕 (twistedSchwartzPhi order twist)) (M * ((h : ℝ) / q)) *
        Kloosterman.reciprocalPhase q (h * (c : ℤ)) (v : ZMod q))

def actualFirstSignedRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (d c aux v : ℕ) (ε : ℤ) (M twist : ℝ) (R H : Finset ℕ) : ℂ :=
  ∑ r ∈ R, ∑ h ∈ H,
    actualFirstFourierAtom A e N hN f DICutoff.order M twist (d * c) aux (d * r) v (ε * h)

def actualFirstRootClassRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (aux : ℕ)
    (haux : aux.Coprime (modulus A)) [NeZero (firstFixedModulus A e aux)]
    (f : ArithmeticFunction ℂ) (d c v : ℕ) (ε : ℤ) (R₀ H₀ C₀ twist a : ℝ)
    (R H : Finset ℕ) : ℂ :=
  typeIFirstClassFourierSum (retainedAuxiliaryRoots A e aux)
    (fun b => (retainedRootCoefficient A preCutoff e
      (SieveModel.markedCoefficients e N hN) aux b haux : ℂ)) (firstFixedModulus A e aux)
    (fun b α β => typeIFirstOuterClassPhase A preCutoff e aux b haux d c v ε α β)
    f d R₀ H₀ C₀ twist a R H c
    (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
    (A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux * v)

theorem actualFirstRootClassRow_cauchy_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux : ℕ) (hsf : Squarefree aux)
    (haux : aux.Coprime (modulus A)) (hauxN : (aux : ℝ) ≤ N ^ (2 * δ))
    [NeZero (firstFixedModulus A e aux)] (f : ArithmeticFunction ℂ) (d c v : ℕ) (ε : ℤ)
    (R₀ H₀ C₀ twist a : ℝ) (R H : Finset ℕ) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    ‖actualFirstRootClassRow A e N hN1 aux haux f d c v ε R₀ H₀ C₀ twist a R H‖ ^ 2 ≤
      N ^ (1 / (10 : ℝ) ^ 18) * actualFirstRootMass A e N hN1 aux haux *
        ((firstFixedModulus A e aux : ℝ) * (min (firstFixedModulus A e aux) H.card : ℕ)) *
          ∑ α : ZMod (firstFixedModulus A e aux), ∑ β : ZMod (firstFixedModulus A e aux),
            ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H (firstFixedModulus A e aux)
              α β c (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
              (A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux * v)‖ ^ 2 := by
  classical
  intro hN1
  letI : NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus preCutoff A.modulus * aux) :=
    inferInstanceAs (NeZero (firstFixedModulus A e aux))
  have hh := typeIFirstClassFourierSum_cauchy (retainedAuxiliaryRoots A e aux)
    (fun b => (retainedRootCoefficient A preCutoff e
      (SieveModel.markedCoefficients e N hN1) aux b haux : ℂ)) (firstFixedModulus A e aux)
    (fun b α β => typeIFirstOuterClassPhase A preCutoff e aux b haux d c v ε α β)
    (fun b hb α β => (typeIFirstOuterClassPhase_norm A preCutoff e aux b haux d c v ε α β).le)
    f d R₀ H₀ C₀ twist a R H c
    (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
    (A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux * v)
  have hm : (∑ b ∈ retainedAuxiliaryRoots A e aux,
      ‖(retainedRootCoefficient A preCutoff e
        (SieveModel.markedCoefficients e N hN1) aux b haux : ℂ)‖) =
      actualFirstRootMass A e N hN1 aux haux := by
    simp only [actualFirstRootMass, Complex.norm_real, Real.norm_eq_abs]
  rw [hm] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hmass := Dispersion.retainedRootCoefficient_l1_bound A preCutoff e hN aux hsf haux hauxN
  have hmass0 : 0 ≤ actualFirstRootMass A e N hN1 aux haux := sum_nonneg fun _ _ => abs_nonneg _
  simpa only [pow_two, actualFirstRootMass] using mul_le_mul_of_nonneg_right hmass hmass0

theorem poissonLabelGood_coprime_fixed {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (short aux r : ℕ)
    (h : Dispersion.poissonLabelGood A e N short aux r) :
    (r * short).Coprime (firstFixedModulus A e aux) := by
  have hW : (r * short).Coprime (preSieveModulus preCutoff A.modulus) :=
    h.2.2.2.2.1.of_dvd_right (dvd_mul_right _ _)
  have haux : (r * short).Coprime aux := h.2.2.2.2.1.of_dvd_right (dvd_mul_left _ _)
  have hAi := slope_coprime_of_coprime_preSieve A preCutoff (e (.inl 0)) hW
  exact (hAi.symm.mul_right hW).mul_right haux

theorem actualFirstFourierAtom_canonical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M twist : ℝ) (short aux r v : ℕ) (h : ℤ)
    [NeZero (r * short)] [NeZero (firstFixedModulus A e aux)]
    (hg : Dispersion.poissonLabelGood A e N short aux r) :
    actualFirstFourierAtom A e N hN f order M twist short aux r v h =
      ∑ a ∈ retainedAuxiliaryRoots A e aux,
        (retainedRootCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) aux a hg.2.1 : ℂ) *
          squarefreeArithmeticFactor f r * typeIFirstCanonicalFourierAtom A preCutoff e aux
            (r * short) a hg.2.1 hg.2.2.2.2.1 order M twist h v := by
  classical
  letI : NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus preCutoff A.modulus * aux) :=
    inferInstanceAs (NeZero (firstFixedModulus A e aux))
  letI : NeZero (A.primeSlopes (e (.inl 0)) *
      (preSieveModulus preCutoff A.modulus * aux * (r * short))) :=
    ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero hg.1.ne_zero) hg.2.2.2.1).ne'⟩
  unfold actualFirstFourierAtom actualFirstLabelFunctional
  rw [dite_eq_left hg]
  exact typeIFirstRootFourierAtom_canonical A preCutoff e (SieveModel.markedCoefficients e N hN)
    f aux r short v order M twist h hg.2.1 hg.2.2.2.2.1

theorem actualFirstSignedRow_good_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (aux : ℕ) (haux : aux.Coprime (modulus A)) [NeZero (firstFixedModulus A e aux)]
    (f : ArithmeticFunction ℂ) (d c v : ℕ) (hd : 0 < d) (hc : 0 < c) (ε : ℤ)
    (M twist R₀ H₀ C₀ : ℝ) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀)
    (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ Dispersion.poissonLabelGood A e N (d * c) aux (d * r)) :
    actualFirstSignedRow A e N hN f d c aux v ε M twist R H =
      if v.Coprime (firstFixedModulus A e aux) then
        ((M / ((firstFixedModulus A e aux : ℝ) * d ^ 2 * R₀ * c) : ℝ) : ℂ) *
          actualFirstRootClassRow A e N hN aux haux f d c v ε R₀ H₀ C₀ twist
            ((ε : ℝ) * M * H₀ / ((firstFixedModulus A e aux : ℝ) * d ^ 2 * R₀ * C₀)) R H
      else 0 := by
  classical
  let F := firstFixedModulus A e aux
  let a := (ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀)
  have he (r : ℕ) (hr : r ∈ R) (h : ℕ) :
      actualFirstFourierAtom A e N hN f DICutoff.order M twist (d * c) aux (d * r) v (ε * h) =
        if v.Coprime F then
          ((M / ((F : ℝ) * d ^ 2 * R₀ * c) : ℝ) : ℂ) *
            typeIFirstRootClassFourierAtom (retainedAuxiliaryRoots A e aux)
              (fun b => (retainedRootCoefficient A preCutoff e
                (SieveModel.markedCoefficients e N hN) aux b haux : ℂ)) F
              (fun b α β => typeIFirstOuterClassPhase A preCutoff e aux b haux d c v ε α β)
              f d c R₀ H₀ C₀ twist a
              (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
              (A.primeSlopes (e (.inl 1)) * F * v) r h
        else 0 := by
    letI : NeZero ((d * r) * (d * c)) :=
      ⟨(Nat.mul_pos (Nat.mul_pos hd (hR r hr).1) (Nat.mul_pos hd hc)).ne'⟩
    have hg := (hR r hr).2
    have hsame : (d * r) * (d * c) = d ^ 2 * r * c := by ring
    have hs : (A.primeSlopes (e (.inl 1))).Coprime (d ^ 2 * r * c) := by
      simpa only [hsame] using hg.2.2.2.2.2
    have hf : (d ^ 2 * r * c).Coprime F := by
      simpa only [hsame] using poissonLabelGood_coprime_fixed A e N (d * c) aux (d * r) hg
    rw [actualFirstFourierAtom_canonical A e N hN f DICutoff.order M twist
      (d * c) aux (d * r) v (ε * h) hg]
    exact typeIFirstCanonicalRoot_scaled A preCutoff e (SieveModel.markedCoefficients e N hN)
      f aux d c r h v hd hc (hR r hr).1 haux hg.2.2.2.2.1 hs hf
      M twist R₀ H₀ C₀ hR₀ hH₀ hC₀ ε
  unfold actualFirstSignedRow
  have hall : (∑ r ∈ R, ∑ h ∈ H,
      actualFirstFourierAtom A e N hN f DICutoff.order M twist (d * c) aux (d * r) v (ε * h)) =
      ∑ r ∈ R, ∑ h ∈ H, if v.Coprime F then
        ((M / ((F : ℝ) * d ^ 2 * R₀ * c) : ℝ) : ℂ) *
          typeIFirstRootClassFourierAtom (retainedAuxiliaryRoots A e aux)
            (fun b => (retainedRootCoefficient A preCutoff e
              (SieveModel.markedCoefficients e N hN) aux b haux : ℂ)) F
            (fun b α β => typeIFirstOuterClassPhase A preCutoff e aux b haux d c v ε α β)
            f d c R₀ H₀ C₀ twist a
            (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
            (A.primeSlopes (e (.inl 1)) * F * v) r h else 0 := by
    apply sum_congr rfl
    intro r hr
    exact sum_congr rfl (fun h hh => he r hr h)
  rw [hall]
  by_cases hv : v.Coprime (firstFixedModulus A e aux)
  · simp only [F, ite_eq_left hv, mul_sum]
    rw [actualFirstRootClassRow, typeIFirstClassFourierSum_eq_atoms, mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [mul_sum]
  · simp only [F, ite_eq_right hv, sum_const_zero]

theorem actualFirstSignedRow_good_cauchy_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux : ℕ) (hsf : Squarefree aux)
    (haux : aux.Coprime (modulus A)) (hauxN : (aux : ℝ) ≤ N ^ (2 * δ))
    [NeZero (firstFixedModulus A e aux)] (f : ArithmeticFunction ℂ) (d c v : ℕ)
    (hd : 0 < d) (hc : 0 < c) (ε : ℤ) (M twist R₀ H₀ C₀ : ℝ)
    (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r ∧ Dispersion.poissonLabelGood A e N (d * c) aux (d * r)) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let F := firstFixedModulus A e aux
    let a := (ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀)
    ‖actualFirstSignedRow A e N hN1 f d c aux v ε M twist R H‖ ^ 2 ≤
      (M / ((F : ℝ) * d ^ 2 * R₀ * c)) ^ 2 *
        (N ^ (1 / (10 : ℝ) ^ 18) * actualFirstRootMass A e N hN1 aux haux *
          ((F : ℝ) * (min F H.card : ℕ)) *
            ∑ α : ZMod F, ∑ β : ZMod F,
              ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H F α β c
                (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
                (A.primeSlopes (e (.inl 1)) * F * v)‖ ^ 2) := by
  classical
  intro hN1 F a
  have hN0 := Threshold.pos_of_quarter_le hN
  have hmass0 : 0 ≤ actualFirstRootMass A e N hN1 aux haux := sum_nonneg fun _ _ => abs_nonneg _
  rw [actualFirstSignedRow_good_eq A e N hN1 aux haux f d c v hd hc ε
    M twist R₀ H₀ C₀ hR₀ hH₀ hC₀ R H hR]
  split_ifs
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (actualFirstRootClassRow_cauchy_M0 A e hN aux hsf haux hauxN
        f d c v ε R₀ H₀ C₀ twist a R H) (sq_nonneg _)
  · simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

theorem poissonLabelGood_scaled_iff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (aux d c r : ℕ)
    (hsf : Squarefree aux) (haux : aux.Coprime (modulus A)) (hauxN : (aux : ℝ) ≤ N ^ (2 * δ))
    (hd : 0 < d) (hc : 0 < c) (hr : 0 < r) :
    Dispersion.poissonLabelGood A e N (d * c) aux (d * r) ↔
      (A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux).Coprime (d ^ 2 * r * c) := by
  have he : (d * r) * (d * c) = d ^ 2 * r * c := by ring
  constructor
  · intro h
    exact Nat.Coprime.mul_left (by simpa only [he] using h.2.2.2.2.2)
      (by simpa only [he] using (poissonLabelGood_coprime_fixed A e N _ _ _ h).symm)
  · intro h
    have hW : modulus A * aux ∣ A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux := by
      refine ⟨A.primeSlopes (e (.inl 1)) * A.primeSlopes (e (.inl 0)), ?_⟩
      dsimp only [firstFixedModulus, SieveModel.modulus]
      ring
    have hJ : A.primeSlopes (e (.inl 1)) ∣
        A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux := dvd_mul_right _ _
    exact ⟨hsf, haux, hauxN, by positivity, by simpa only [he] using (h.of_dvd_left hW).symm,
      by simpa only [he] using h.of_dvd_left hJ⟩

theorem actualFirstSignedRow_good_filter {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (d c aux v : ℕ) (ε : ℤ) (M twist : ℝ) (R H : Finset ℕ) :
    actualFirstSignedRow A e N hN f d c aux v ε M twist R H =
      actualFirstSignedRow A e N hN f d c aux v ε M twist
        (R.filter (fun r => Dispersion.poissonLabelGood A e N (d * c) aux (d * r))) H := by
  classical
  unfold actualFirstSignedRow
  symm
  apply sum_subset (filter_subset _ _)
  intro r hr hn
  have hbad : ¬Dispersion.poissonLabelGood A e N (d * c) aux (d * r) := by
    intro hg
    exact hn (mem_filter.mpr ⟨hr, hg⟩)
  apply sum_eq_zero
  intro h hh
  simp only [actualFirstFourierAtom, actualFirstLabelFunctional, dite_eq_right hbad]

theorem principalFourierRow_good_filter {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (aux : ℕ)
    (hsf : Squarefree aux) (haux : aux.Coprime (modulus A)) (hauxN : (aux : ℝ) ≤ N ^ (2 * δ))
    (f : ArithmeticFunction ℂ) (d c v : ℕ) (hd : 0 < d) (hc : 0 < c)
    (B : ℤ) (R₀ H₀ C₀ twist a : ℝ) (R H : Finset ℕ) (hR : ∀ r ∈ R, 0 < r)
    (F : ℕ) [NeZero F] (α β : ZMod F) :
    typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a
      (R.filter (fun r => Dispersion.poissonLabelGood A e N (d * c) aux (d * r))) H F α β c B
        (A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux * v) =
      typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H F α β c B
        (A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux * v) := by
  classical
  have he : R.filter (fun r => Dispersion.poissonLabelGood A e N (d * c) aux (d * r)) =
      R.filter (fun r => (A.primeSlopes (e (.inl 1)) * firstFixedModulus A e aux).Coprime
        (d ^ 2 * r * c)) := by
    ext r
    simp only [mem_filter]
    exact and_congr_right (fun hr => poissonLabelGood_scaled_iff A e N aux d c r hsf haux hauxN hd hc (hR r hr))
  rw [he]
  exact typeIFirstPrincipalFourierRow_coprime_filter f d c _ v B R₀ H₀ C₀ twist a R H F α β

theorem actualFirstSignedRow_cauchy_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux : ℕ) (hsf : Squarefree aux)
    (haux : aux.Coprime (modulus A)) (hauxN : (aux : ℝ) ≤ N ^ (2 * δ))
    [NeZero (firstFixedModulus A e aux)] (f : ArithmeticFunction ℂ) (d c v : ℕ)
    (hd : 0 < d) (hc : 0 < c) (ε : ℤ) (M twist R₀ H₀ C₀ : ℝ)
    (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀) (R H : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let F := firstFixedModulus A e aux
    let a := (ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀)
    ‖actualFirstSignedRow A e N hN1 f d c aux v ε M twist R H‖ ^ 2 ≤
      (M / ((F : ℝ) * d ^ 2 * R₀ * c)) ^ 2 *
        (N ^ (1 / (10 : ℝ) ^ 18) * actualFirstRootMass A e N hN1 aux haux *
          ((F : ℝ) * (min F H.card : ℕ)) *
            ∑ α : ZMod F, ∑ β : ZMod F,
              ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H F α β c
                (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
                (A.primeSlopes (e (.inl 1)) * F * v)‖ ^ 2) := by
  classical
  intro hN1 F a
  let Rg := R.filter (fun r => Dispersion.poissonLabelGood A e N (d * c) aux (d * r))
  have hRg : ∀ r ∈ Rg, 0 < r ∧ Dispersion.poissonLabelGood A e N (d * c) aux (d * r) :=
    fun r hr => ⟨hR r (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  have hh := actualFirstSignedRow_good_cauchy_M0 A e hN aux hsf haux hauxN f d c v hd hc ε
    M twist R₀ H₀ C₀ hR₀ hH₀ hC₀ Rg H hRg
  have he (α β : ZMod F) :
      typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a Rg H F α β c
        (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
        (A.primeSlopes (e (.inl 1)) * F * v) =
      typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a R H F α β c
        (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
        (A.primeSlopes (e (.inl 1)) * F * v) :=
    principalFourierRow_good_filter A e N aux hsf haux hauxN f d c v hd hc _
      R₀ H₀ C₀ twist a R H hR F α β
  change ‖actualFirstSignedRow A e N hN1 f d c aux v ε M twist Rg H‖ ^ 2 ≤
    (M / ((F : ℝ) * d ^ 2 * R₀ * c)) ^ 2 *
      (N ^ (1 / (10 : ℝ) ^ 18) * actualFirstRootMass A e N hN1 aux haux *
        ((F : ℝ) * (min F H.card : ℕ)) *
          ∑ α : ZMod F, ∑ β : ZMod F,
            ‖typeIFirstPrincipalFourierRow f d R₀ H₀ C₀ twist a Rg H F α β c
              (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
              (A.primeSlopes (e (.inl 1)) * F * v)‖ ^ 2) at hh
  simp_rw [he] at hh
  rw [actualFirstSignedRow_good_filter A e N hN1 f d c aux v ε M twist R H]
  exact hh

end
end Erdos287.ClassicalDI.TypeI
