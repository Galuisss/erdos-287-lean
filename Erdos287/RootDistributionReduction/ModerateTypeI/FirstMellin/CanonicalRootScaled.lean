import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.CanonicalMainCongruence
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GenericClassAtoms

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 theorem typeIFirstCanonicalRoot_scaled {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ)
    (f : ArithmeticFunction ℂ) (aux d c r h v : ℕ) (hd : 0 < d) (hc : 0 < c) (hr : 0 < r)
    [NeZero (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux)]
    (haux : aux.Coprime (preSieveModulus U A.modulus))
    (hmain : ((d * r) * (d * c)).Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime (d ^ 2 * r * c))
    (hF : (d ^ 2 * r * c).Coprime
      (A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux))
    (M τ R₀ H₀ C₀ : ℝ) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) (hC₀ : 0 < C₀) (ε : ℤ) :
    letI : NeZero ((d * r) * (d * c)) := ⟨(by positivity : 0 < (d * r) * (d * c)).ne'⟩
    let F := A.primeSlopes (e (.inl 0)) * preSieveModulus U A.modulus * aux
    (∑ b ∈ retainedAuxiliaryRoots A e aux,
      (retainedRootCoefficient A U e lam aux b haux : ℂ) * squarefreeArithmeticFactor f (d * r) *
        typeIFirstCanonicalFourierAtom A U e aux ((d * r) * (d * c)) b haux hmain DICutoff.order M τ (ε * h) v) =
      if v.Coprime F then
        ((M / ((F : ℝ) * d ^ 2 * R₀ * c) : ℝ) : ℂ) *
          typeIFirstRootClassFourierAtom (retainedAuxiliaryRoots A e aux)
            (fun b : ℕ ↦ (retainedRootCoefficient A U e lam aux b haux : ℂ)) F
            (fun (b : ℕ) (α β : ZMod F) ↦ typeIFirstOuterClassPhase A U e aux b haux d c v ε α β)
            f d c R₀ H₀ C₀ τ ((ε : ℝ) * M * H₀ / ((F : ℝ) * d ^ 2 * R₀ * C₀))
            (ε * ((A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))))
            (A.primeSlopes (e (.inl 1)) * F * v) r h
      else 0 := by
  classical
  intro F
  letI : NeZero ((d * r) * (d * c)) := ⟨(by positivity : 0 < (d * r) * (d * c)).ne'⟩
  letI : NeZero (d ^ 2 * r * c) := ⟨(by positivity : 0 < d ^ 2 * r * c).ne'⟩
  have he : (d * r) * (d * c) = d ^ 2 * r * c := by ring
  have hm : (d ^ 2 * r * c).Coprime (preSieveModulus U A.modulus * aux) := by
    simpa only [he] using hmain
  have ha (b : ℕ) :
      typeIFirstCanonicalFourierAtom A U e aux ((d * r) * (d * c)) b haux hmain DICutoff.order M τ (ε * h) v =
        typeIFirstCanonicalFourierAtom A U e aux (d ^ 2 * r * c) b haux hm DICutoff.order M τ (ε * h) v :=
    typeIFirstCanonicalFourierAtom_main_congr A U e aux ((d * r) * (d * c)) (d ^ 2 * r * c) b
      he haux hmain hm DICutoff.order M τ (ε * h) v
  simp_rw [ha]
  unfold typeIFirstRootClassFourierAtom
  by_cases hv : v.Coprime F
  · rw [ite_eq_left hv, mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [typeIFirstCanonicalFourierAtom_scaled_classes A U e aux b d c r h v hd hc hr
      haux hm hslope hF DICutoff.order M τ R₀ H₀ C₀ hR₀ hH₀ hC₀ ε (r : ZMod F) (h : ZMod F) rfl rfl,
      ite_eq_left hv]
    unfold typeIFirstFourierColumn
    ring
  · rw [ite_eq_right hv]
    apply sum_eq_zero
    intro b hb
    rw [typeIFirstCanonicalFourierAtom_scaled_classes A U e aux b d c r h v hd hc hr
      haux hm hslope hF DICutoff.order M τ R₀ H₀ C₀ hR₀ hH₀ hC₀ ε (r : ZMod F) (h : ZMod F) rfl rfl,
      ite_eq_right hv, mul_zero]

end

end Erdos287.PairPrimeMoment
