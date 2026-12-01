import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.ScaleAlgebra
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.RootPhases

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped SchwartzMap FourierTransform

 theorem reciprocalPhase_nat_modulus_congr (q q' : ℕ) [NeZero q] [NeZero q']
    (he : q = q') (b : ℤ) (v : ℕ) :
    Kloosterman.reciprocalPhase q b (v : ZMod q) =
      Kloosterman.reciprocalPhase q' b (v : ZMod q') := by
  subst q'
  rfl

 def typeIFirstCanonicalFourierAtom {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a : ℕ) [NeZero main]
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (order : ℕ) (M τ : ℝ) (h : ℤ) (v : ℕ) : ℂ :=
  let Q := main * (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)
  (Q : ℂ)⁻¹ * (M : ℂ) * (𝓕 (twistedSchwartzPhi order τ)) (M * ((h : ℝ) / Q)) *
    Kloosterman.reciprocalPhase Q
      (h * (canonicalPrimeResidue A U e aux main a haux hmain : ℤ)) (v : ZMod Q)

 theorem typeIFirstCanonicalFourierAtom_eq_literal {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux main a : ℕ) [NeZero main]
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    [NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main))]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : main.Coprime (preSieveModulus U A.modulus * aux))
    (order : ℕ) (M τ : ℝ) (h : ℤ) (v : ℕ) :
    let Q := A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main)
    typeIFirstCanonicalFourierAtom A U e aux main a haux hmain order M τ h v =
      (Q : ℂ)⁻¹ * (M : ℂ) * (𝓕 (twistedSchwartzPhi order τ)) (M * ((h : ℝ) / Q)) *
        Kloosterman.reciprocalPhase Q
          (h * (canonicalPrimeResidue A U e aux main a haux hmain : ℤ)) (v : ZMod Q) := by
  have he : A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main) =
      main * (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux) := by ring
  dsimp only [typeIFirstCanonicalFourierAtom]
  rw [reciprocalPhase_nat_modulus_congr _ _ he
    (h * (canonicalPrimeResidue A U e aux main a haux hmain : ℤ)) v]
  simp only [he]

 theorem typeIFirstCanonicalFourierAtom_scaled_classes {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (aux a d c r h v : ℕ) (hd : 0 < d) (hc : 0 < c) (hr : 0 < r)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : (d ^ 2 * r * c).Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime (d ^ 2 * r * c))
    (hF : (d ^ 2 * r * c).Coprime
      (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux))
    (order : ℕ) (M τ R₀ H₀ C₀ : ℝ) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀) (ε : ℤ)
    (α β : ZMod (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux))
    (hα : (r : ZMod _) = α) (hβ : (h : ZMod _) = β) :
    letI : NeZero (d ^ 2 * r * c) := ⟨(by positivity : 0 < d ^ 2 * r * c).ne'⟩
    let F := A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux
    typeIFirstCanonicalFourierAtom A U e aux (d ^ 2 * r * c) a haux hmain order M τ (ε * h) v =
      if v.Coprime F then
        ((M / ((F : ℝ) * d ^ 2 * R₀ * c) : ℝ) : ℂ) *
          typeIFirstOuterClassPhase A U e aux a haux d c v ε α β *
          (((R₀ / (r : ℝ) : ℝ) : ℂ) * (𝓕 (twistedSchwartzPhi order τ))
            (((ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀)) * ((h : ℝ) / H₀) /
              (((r : ℝ) / R₀) * ((c : ℝ) / C₀))) *
            typeIFirstPrincipalPhase d c
              (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
              (A.primeSlopes (e (.inl 1)) * F * v) r h)
      else 0 := by
  classical
  intro F
  letI : NeZero (d ^ 2 * r * c) := ⟨(by positivity : 0 < d ^ 2 * r * c).ne'⟩
  have hFpos : 0 < F := NeZero.pos _
  have hFr : (F : ℝ) ≠ 0 := by exact_mod_cast hFpos.ne'
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrr : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcr : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hQℝ : (((d ^ 2 * r * c) * F : ℕ) : ℝ) = (F : ℝ) * d ^ 2 * r * c := by push_cast; ring
  have hQℂ : (((d ^ 2 * r * c) * F : ℕ) : ℂ) = (F : ℂ) * d ^ 2 * r * c := by push_cast; ring
  unfold typeIFirstCanonicalFourierAtom
  dsimp only
  rw [canonicalFirstPoissonPhase_scaled_classes A U e aux a d c r h v haux hmain hslope hF ε α β hα hβ]
  split_ifs with hv
  · rw [hQℝ, hQℂ]
    have he : ((ε * (h : ℤ) : ℤ) : ℝ) = (ε : ℝ) * (h : ℝ) := by push_cast; rfl
    rw [he, typeIFirst_fourier_argument_scaled _ _ _ _ _ _ _ _ _ _ hFr hdr hR₀.ne' hH₀.ne' hC₀.ne' hrr hcr,
      typeIFirst_fourier_weight_scaled F d r c R₀ M hFpos hd hr hc hR₀.ne']
    ring
  · simp only [mul_zero]

end

end Erdos287.PairPrimeMoment
