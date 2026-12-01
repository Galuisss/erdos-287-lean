import Erdos287.ClassicalDI.TypeI.Row
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.MoebiusIdentity

namespace Erdos287.ClassicalDI.Dispersion.GammaFactored

noncomputable section

open Finset SieveModel SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def divisorFilter (d : ℕ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun r => if d ∣ r then squarefreeArithmeticFactor f r else 0, by
    simp only [dvd_zero, ite_true, ArithmeticFunction.map_zero]⟩

def unitLabelPoint {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (short aux r m : ℕ) : ℂ := by
  classical
  exact if h : poissonLabelGood A e N short aux r then
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    let Q := A.primeSlopes (e (.inl 0)) * (modulus A * aux * (r * short))
    letI : NeZero Q := ⟨(canonical_prime_modulus_pos A preCutoff e
      (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    unitRootShortRow (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      Q (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      {1} (fun _ => 1) m
  else 0

def unitWFCoprimePoint {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S m : ℕ) : ℂ :=
  ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, (if r.Coprime s then (1 : ℂ) else 0) *
    (squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        if (r * s, aux) ∈ P then unitLabelPoint A e N hN f s aux r m else 0)

def unitWFCoprimePrefixPoint {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => d ≤ K), (ArithmeticFunction.moebius d : ℂ) *
    ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        if (r * s, aux) ∈ P then unitLabelPoint A e N hN f s aux r m else 0 else 0

def unitWFCoprimeTailPoint {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) : ℂ :=
  ∑ d ∈ Ioc K D, (ArithmeticFunction.moebius d : ℂ) *
    ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        if (r * s, aux) ∈ P then unitLabelPoint A e N hN f s aux r m else 0 else 0

def coprimeFactoredRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S : Finset ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ :=
  ∑ r ∈ T, ∑ s ∈ S, (if r.Coprime s then (1 : ℂ) else 0) *
    (squarefreeArithmeticFactor g s *
      ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
        if (r * s, aux) ∈ P then TypeI.actualTypeILabelRow A e N hN f s aux r V β σ₀ block j box L R X Y else 0)

def mobiusFactoredPrefixRow {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S : Finset ℕ) (K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (σ₀ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ) (L R X Y : ℕ) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => d ≤ K), (ArithmeticFunction.moebius d : ℂ) *
    TypeI.actualTypeIPairCarrierFactoredRow A e N hN (divisorFilter d f) (divisorFilter d g)
      P S T V β σ₀ block j box L R X Y

end
end Erdos287.ClassicalDI.Dispersion.GammaFactored
