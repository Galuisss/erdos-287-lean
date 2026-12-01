import Erdos287.ClassicalDI.TypeI.Smoothing.HB
import Erdos287.RootDistributionReduction.ModerateTypeI.JointSchwartz
import Erdos287.RootDistributionReduction.ModerateTypeI.LongPoisson

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualUnitLabelSchwartzPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (q aux v : ℕ) : ℂ :=
  actualFirstLabelFunctional A e N hN f 1 aux q
    (fun Q _ c => ∑' h : ℤ, if h = 0 then 0 else unitSingleSchwartzFrequency ψ Q c {v} (fun _ => 1) h)

theorem actualUnitLabelSchwartzPoisson_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (ψ : 𝓢(ℝ, ℂ)) (Y q aux v : ℕ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * actualUnitLabelPoint A e N hN f q aux (u * v)) =
      actualUnitLabelSchwartzPoisson A e N hN f ψ q aux v := by
  classical
  unfold actualUnitLabelPoint actualUnitLabelSchwartzPoisson actualFirstLabelFunctional
  by_cases h : Dispersion.poissonLabelGood A e N 1 aux q
  · simp only [dite_eq_left h]
    letI : NeZero (q * 1) := ⟨h.2.2.2.1.ne'⟩
    letI : NeZero (firstLabelModulus A e 1 aux q) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) *
        (preSieveModulus preCutoff A.modulus * aux * (q * 1))) :=
      ⟨(canonical_prime_modulus_pos A preCutoff e (Nat.pos_of_ne_zero h.1.ne_zero) h.2.2.2.1).ne'⟩
    exact unitRootSchwartz_product_poisson _ _ ψ Y _ _ (fun a ha =>
      canonicalPrimeResidue_coprime A preCutoff e aux (q * 1) a h.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha) v hψ
  · simp only [dite_eq_right h, mul_zero, sum_const_zero]

theorem actualUnitPointOnPairs_schwartz_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (ψ : 𝓢(ℝ, ℂ)) (Y v : ℕ)
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0) :
    (∑ u ∈ Icc 0 Y, ψ u * actualUnitPointOnPairs A e N hN f S (u * v)) =
      ∑ p ∈ S, actualUnitLabelSchwartzPoisson A e N hN f ψ p.1 p.2 v := by
  simp only [actualUnitPointOnPairs, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun p hp => actualUnitLabelSchwartzPoisson_eq A e N hN f ψ Y p.1 p.2 v hψ)

theorem actualTypeIJointSmooth_poisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (r : ℕ)
    {wM : ℝ} (hwM : 0 < wM) (wX : ℝ) (hwX : 0 < wX)
    (B j i : ℕ) (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ)
    (L R X Y : ℕ) (hL : 0 < L) (hYB : Y ≤ B) :
    actualTypeIJointSmooth A e N hN f S r wM wX (Icc 1 B) V
      (fun u => if i = j + (j - 1) then (Real.log u : ℂ) else 1) β L R X Y =
      ∑ v ∈ V, β v * ∑ p ∈ S, actualUnitLabelSchwartzPoisson A e N hN f
        (typeIJointSchwartz r hwM wX j i L R hL X Y v) p.1 p.2 v := by
  classical
  unfold actualTypeIJointSmooth
  apply sum_congr rfl
  intro v hv
  congr 1
  let ψ := typeIJointSchwartz r hwM wX j i L R hL X Y v
  have hψ : ∀ x : ℝ, x < 0 ∨ (B : ℝ) < x → ψ x = 0 := by
    intro x hx
    dsimp only [ψ]
    rw [typeIJointSchwartz_apply, typeIJointCutoff]
    rcases hx with hx | hx
    · rw [typeILongCutoff_zero_left r hwM (hx.le.trans (Nat.cast_nonneg _)), zero_mul,
        Complex.ofReal_zero, mul_zero]
    · have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hV v hv
      have hx0 : 0 ≤ x := (Nat.cast_nonneg B).trans hx.le
      have hyx : (Y : ℝ) ≤ x * v := calc
        (Y : ℝ) ≤ (B : ℝ) := by exact_mod_cast hYB
        _ ≤ x := hx.le
        _ ≤ x * v := le_mul_of_one_le_right hx0 hv1
      have hz : typeILongCutoff r wX X Y (x * v) = 0 := typeILongCutoff_zero_right r hwX hyx
      rw [hz, mul_zero, Complex.ofReal_zero, mul_zero]
  calc
    _ = ∑ u ∈ Icc 1 B, ψ u * actualUnitPointOnPairs A e N hN f S (u * v) := by
      apply sum_congr rfl
      intro u hu
      dsimp only [ψ]
      rw [typeIJointSchwartz_apply]
    _ = ∑ u ∈ Icc 0 B, ψ u * actualUnitPointOnPairs A e N hN f S (u * v) := by
      apply sum_subset (by intro u hu; exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hu).2⟩)
      intro u hu hnot
      have hu0 : u = 0 := by
        have hh := mem_Icc.mp hu
        have hn : ¬(1 ≤ u ∧ u ≤ B) := by simpa only [mem_Icc] using hnot
        omega
      subst u
      have hz : ψ 0 = 0 := by
        dsimp only [ψ]
        rw [typeIJointSchwartz_apply, typeIJointCutoff, typeILongCutoff_zero_left r hwM (Nat.cast_nonneg _),
          zero_mul, Complex.ofReal_zero, mul_zero]
      rw [Nat.cast_zero, hz, zero_mul]
    _ = _ := actualUnitPointOnPairs_schwartz_poisson A e N hN f S ψ B v hψ

def actualTypeIJointHBPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (r X Y : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 (Y / 2 ^ box i),
    (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ) *
      ∑ p ∈ S, actualUnitLabelSchwartzPoisson A e N hN f
        (typeIJointSchwartz r (typeILongWidth_pos (zero_lt_one.trans hN) (M := 2 ^ box i) (Nat.two_pow_pos _))
          ((Y : ℝ) * N ^ (-typeISmoothingExponent)) j i.val (2 ^ box i - 1) (2 ^ (box i + 1) - 1)
          (by omega) (hbWindowLower X block) (hbWindowUpper Y block) v) p.1 p.2 v

theorem actualTypeIJointSmooth_eq_hbPoisson {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (σ : ℝ) (block j : ℕ)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (i : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length) (hM : 2 ≤ 2 ^ box i)
    (r X Y : ℕ) (hY0 : 0 < Y) :
    actualTypeIJointSmooth A e N hN f S r (typeILongWidth N (2 ^ box i))
      ((Y : ℝ) * N ^ (-typeISmoothingExponent)) (Icc 1 Y) (Icc 1 (Y / 2 ^ box i))
      (fun u => if i.val = j + (j - 1) then (Real.log u : ℂ) else 1)
      (fun v => (hbBoxRight (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) v : ℂ))
      (2 ^ box i - 1 : ℕ) (2 ^ (box i + 1) - 1 : ℕ) (hbWindowLower X block) (hbWindowUpper Y block) =
      actualTypeIJointHBPoisson A e N hN f S σ block j box i hM r X Y := by
  have hwX : 0 < (Y : ℝ) * N ^ (-typeISmoothingExponent) :=
    mul_pos (by exact_mod_cast hY0) (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _)
  exact actualTypeIJointSmooth_poisson A e N hN f S r
    (typeILongWidth_pos (zero_lt_one.trans hN) (M := 2 ^ box i) (Nat.two_pow_pos _)) _ hwX
    Y j i.val (Icc 1 (Y / 2 ^ box i)) (fun v hv => (mem_Icc.mp hv).1) _ _ _ _ _ (by omega) (min_le_left _ _)

end
end Erdos287.ClassicalDI.TypeI
