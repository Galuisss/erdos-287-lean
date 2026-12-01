import Erdos287.ClassicalDI.TypeI.Smoothing.Final
import Erdos287.ClassicalDI.TypeI.FirstMellin
import Erdos287.RootDistributionReduction.ModerateTypeI.CommonHeight.Actual
import Erdos287.RootDistributionReduction.ModerateTypeI.RamanujanPayment.Joint

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

def actualFirstSchwartzPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (short aux r v : ℕ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r
    (fun Q _ c => ∑' h : ℤ, if h = 0 then 0 else unitSingleSchwartzFrequency ψ Q c {v} (fun _ => 1) h)

def actualFirstCenteredTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (short aux r v : ℕ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r (fun Q _ c =>
    ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0,
      unitSingleSchwartzFrequency ψ Q c {v} (fun _ => 1) h)

def actualFirstRamanujan {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (short aux r v : ℕ) : ℂ :=
  actualFirstLabelFunctional A e N hN f short aux r (fun Q _ _ =>
    ∑ h ∈ (DIPoisson.finiteFrequencies ⌊H⌋₊).erase 0, unitRamanujanSchwartzFrequency ψ Q v h)

def actualFirstSchwartzTail {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (short aux r v : ℕ) : ℂ :=
  actualFirstSchwartzPoisson A e N hN f ψ short aux r v -
    actualFirstCenteredTruncation A e N hN f ψ H short aux r v

theorem actualFirstCenteredTruncation_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (short aux r v : ℕ) :
    actualFirstCenteredTruncation A e N hN f ψ H short aux r v =
      actualFirstPrincipal A e N hN f ψ H short aux r v -
        actualFirstRamanujan A e N hN f ψ H short aux r v := by
  classical
  unfold actualFirstCenteredTruncation actualFirstPrincipal actualFirstRamanujan actualFirstLabelFunctional
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus preCutoff A.modulus * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact typeIFirstRootCommon_split (retainedAuxiliaryRoots A e aux)
      (retainedRootWFWeight A preCutoff e (SieveModel.markedCoefficients e N hN) f aux r h.2.1)
      ψ (firstLabelModulus A e short aux r)
      (fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1)
      (fun a ha => canonicalPrimeResidue_coprime A preCutoff e aux (r * short) a
        h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha) H v
  · simp only [dite_eq_right h, sub_self]

theorem actualFirstSchwartzPoisson_split {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (short aux r v : ℕ) :
    actualFirstSchwartzPoisson A e N hN f ψ short aux r v =
      actualFirstPrincipal A e N hN f ψ H short aux r v -
        actualFirstRamanujan A e N hN f ψ H short aux r v +
          actualFirstSchwartzTail A e N hN f ψ H short aux r v := by
  rw [← actualFirstCenteredTruncation_split]
  unfold actualFirstSchwartzTail
  ring

theorem actualFirstSchwartzTail_common_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 0 < M) (hMN : M ≤ N ^ (3 : ℕ))
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (ψ : 𝓢(ℝ, ℂ)) (B short aux r v : ℕ) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    (hQ : (firstLabelModulus A e short aux r : ℝ) ≤ N ^ (3 : ℕ))
    (hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0)
    (hder : M ^ DICutoff.order * (∫ x : ℝ, ‖iteratedDeriv DICutoff.order (ψ : ℝ → ℂ) x‖) ≤
      M * N ^ ((DICutoff.order : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18))
    (hH : typeIPowerHeight N M (firstLabelModulus A e short aux r) ≤ H) :
    ‖actualFirstSchwartzTail A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))
      f ψ H short aux r v‖ ≤ N ^ (-96 : ℝ) := by
  classical
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  unfold actualFirstSchwartzTail actualFirstSchwartzPoisson actualFirstCenteredTruncation actualFirstLabelFunctional
  by_cases h : Dispersion.poissonLabelGood A e N short aux r
  · simp only [dite_eq_left h]
    letI : NeZero (r * short) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e short aux r) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus preCutoff A.modulus * aux * (r * short))) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    let S := retainedAuxiliaryRoots A e aux
    let C := retainedRootWFWeight A preCutoff e
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) f aux r h.2.1
    let c := fun a => canonicalPrimeResidue A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1
    have hc (a : ℕ) (ha : a ∈ S) : (c a).Coprime (firstLabelModulus A e short aux r) :=
      canonicalPrimeResidue_coprime A preCutoff e aux (r * short) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha
    have hb := unitRootCommonCutoff_tail_M26 S C (Threshold.legacy_quarter_le hN) hM hMN
      ψ B (firstLabelModulus A e short aux r) v c hc hQ hψ hder hH
    rw [unitRootSchwartz_product_poisson S C ψ B (firstLabelModulus A e short aux r) c hc v hψ] at hb
    apply hb.trans
    have hm := Dispersion.retainedRootWFWeight_l1_bound A preCutoff e hN f hf aux r
      h.1 h.2.1 h.2.2.1 hr hrN
    calc
      _ ≤ N ^ (2 / (10 : ℝ) ^ 18) * N ^ (-97 : ℝ) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = N ^ (2 / (10 : ℝ) ^ 18 - 97) := by rw [← Real.rpow_add hN0]; congr 1
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · simp only [dite_eq_right h, sub_self, norm_zero]
    positivity

theorem actualFirstSchwartzTail_joint_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N H : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 2 ≤ M) (hY : 0 < Y)
    (j i X Z B v : ℕ) (hR : ((2 * M - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (hZB : Z ≤ B) (hv : 0 < v) (hMv : M * v ≤ Y)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short aux r : ℕ) (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ))
    (hQ : (firstLabelModulus A e short aux r : ℝ) ≤ N ^ (3 : ℕ))
    (hH : typeIPowerHeight N M (firstLabelModulus A e short aux r) ≤ H) :
    let hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
    let ψ := typeIJointSchwartz DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) (M := M) (by omega)) (typeILongWidth N Y)
      j i (M - 1) (2 * M - 1) (by omega) X Z v
    ‖actualFirstSchwartzTail A e N hN1 f ψ H short aux r v‖ ≤ N ^ (-96 : ℝ) := by
  intro hN1 ψ
  have hM0 : 0 < M := by omega
  have hMN : (M : ℝ) ≤ N ^ (3 : ℕ) :=
    (show (M : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) by exact_mod_cast (show M ≤ 2 * M - 1 by omega)).trans hR
  apply actualFirstSchwartzTail_common_M0 A e hN (by exact_mod_cast hM0) hMN f hf ψ B short aux r v hr hrN hQ
  · exact typeIJointSchwartz_finite_nat_support DICutoff.order
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hM0)
      (typeILongWidth_pos (Threshold.pos_of_quarter_le hN) hY) j i (M - 1) (2 * M - 1) X Z B v (by omega) hZB hv
  · exact typeIJointSchwartz_high_l1_M26 (Threshold.legacy_quarter_le hN) M Y hM hY j i hR X Z v
      (by rw [abs_of_nonneg (Nat.cast_nonneg v)]; exact_mod_cast hMv)
  · exact hH

end
end Erdos287.ClassicalDI.TypeI
