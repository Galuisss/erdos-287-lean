import Erdos287.ClassicalDI.TypeI.FirstCauchy
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ModelLinearity

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

def actualFirstPrincipal {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (short aux r v : ℕ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r (fun q _ c =>
    ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
      (q : ℂ)⁻¹ * (𝓕 ψ) ((h : ℝ) / q) *
        Kloosterman.reciprocalPhase q (h * (c : ℤ)) (v : ZMod q))

def actualFirstFourierModel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M twist H : ℝ) (short aux r v : ℕ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r (fun q _ c =>
    ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
      (q : ℂ)⁻¹ * (M : ℂ) *
        (𝓕 (twistedSchwartzPhi order twist)) (M * ((h : ℝ) / q)) *
        Kloosterman.reciprocalPhase q (h * (c : ℤ)) (v : ZMod q))

theorem actualFirstFourierModel_integrable {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (order : ℕ) {M : ℝ} (hM : 0 < M) (H : ℝ)
    (short aux r v : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ => productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
      actualFirstFourierModel A e N hN f order M (2 * Real.pi * (p.1 - p.2)) H short aux r v)
      (volume.prod volume) := by
  classical
  unfold actualFirstFourierModel actualFirstLabelFunctional
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact typeIFirstRootFourierModel_integrable (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      (firstLabelModulus A e short aux r)
      (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      H v order g₁ g₂ hM
  · simp only [dite_eq_right h, mul_zero]
    exact integrable_zero _ _ _

theorem actualFirstPrincipal_profile_mellin {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (order : ℕ) {M : ℝ} (hM : 0 < M) (H : ℝ)
    (short aux r v : ℕ) (hv : 0 < v) (g₁ g₂ ψ : 𝓢(ℝ, ℂ))
    (hψ : ∀ u : ℝ, ψ u = DICutoff.schwartzPhi order (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    actualFirstPrincipal A e N hN f ψ H short aux r v =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 v p.1 p.2 *
        actualFirstFourierModel A e N hN f order M (2 * Real.pi * (p.1 - p.2)) H short aux r v
        ∂(volume.prod volume) := by
  classical
  unfold actualFirstPrincipal actualFirstFourierModel actualFirstLabelFunctional
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact typeIFirstRootPrincipal_profile_mellin (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      (firstLabelModulus A e short aux r)
      (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      H v order g₁ g₂ ψ hM hv hψ
  · simp only [dite_eq_right h, mul_zero, integral_zero]

theorem actualFirstFourierModel_signed_atoms {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (order : ℕ) (M twist H : ℝ) (short aux r v : ℕ) :
    actualFirstFourierModel A e N hN f order M twist H short aux r v =
      ∑ negative : Bool, ∑ h ∈ Icc 1 ⌊H⌋₊,
        actualFirstFourierAtom A e N hN f order M twist short aux r v
          (typeIFirstSignedFrequency negative h) := by
  classical
  unfold actualFirstFourierModel actualFirstFourierAtom actualFirstLabelFunctional
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e
        (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact typeIFirstRootFourierModel_signed_atoms (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      (firstLabelModulus A e short aux r)
      (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      H v order M twist
  · simp only [dite_eq_right h, sum_const_zero]

theorem actualFirstLabelFunctional_sf_scaling {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (short aux r : ℕ) (z : ℂ)
    (G : (q : ℕ) → [NeZero q] → ℕ → ℂ)
    (hfg : squarefreeArithmeticFactor g r = z * squarefreeArithmeticFactor f r) :
    actualFirstLabelFunctional A e N hN g short aux r G =
      z * actualFirstLabelFunctional A e N hN f short aux r G := by
  classical
  unfold actualFirstLabelFunctional
  split_ifs
  · simp only [retainedRootWFWeight, hfg, mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  · exact (mul_zero z).symm

theorem actualFirstFourierModel_twist {n q : ℕ} [NeZero q] (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (m : ZMod q) (order : ℕ) (M twist H : ℝ) (short aux r v : ℕ) :
    actualFirstFourierModel A e N hN (additiveWFTwist f m) order M twist H short aux r v =
      ZMod.stdAddChar (m * (r : ZMod q)) *
        actualFirstFourierModel A e N hN f order M twist H short aux r v := by
  apply actualFirstLabelFunctional_sf_scaling
  change (if Squarefree r then f r * ZMod.stdAddChar (m * (r : ZMod q)) else 0) =
    ZMod.stdAddChar (m * (r : ZMod q)) * (if Squarefree r then f r else 0)
  split_ifs <;> ring

theorem actualFirstFourierModel_scaled_interval_majorant {n q : ℕ} [NeZero q]
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) (f : ArithmeticFunction ℂ) (order : ℕ) (M twist H : ℝ)
    (d c aux v L U : ℕ) (hd : 0 < d) (hc : 0 < c) (hLU : L ≤ U) (hU : U < q)
    (R : Finset ℕ) (hR : ∀ r ∈ R, d * r < q) :
    ‖∑ r ∈ R, if L < (d * r) * (d * c) ∧ (d * r) * (d * c) ≤ U then
      actualFirstFourierModel A e N hN f order M twist H (d * c) aux (d * r) v else 0‖ ^ 2 ≤
      (3 + 2 * Real.log q) * ∑ m : ZMod q, intervalFrequencyEnvelope q (-m) *
        ‖∑ r ∈ R, actualFirstFourierModel A e N hN (additiveWFTwist f m)
          order M twist H (d * c) aux (d * r) v‖ ^ 2 := by
  classical
  have hinj : ∀ a ∈ R, ∀ b ∈ R, d * a = d * b → a = b :=
    fun a ha b hb he => Nat.eq_of_mul_eq_mul_left hd he
  have hh := moving_product_row_sq_le (q := q) (R.image (fun r => d * r)) (fun _ => (1 : ℂ))
    (fun _ r => actualFirstFourierModel A e N hN f order M twist H (d * c) aux r v)
    hLU (Nat.mul_pos hd hc) hU (by
      intro r hr
      obtain ⟨r', hr', rfl⟩ := mem_image.mp hr
      exact hR r' hr')
  simpa only [one_mul, Nat.mul_comm, actualFirstFourierModel_twist, sum_image hinj] using hh

end
end Erdos287.ClassicalDI.TypeI
