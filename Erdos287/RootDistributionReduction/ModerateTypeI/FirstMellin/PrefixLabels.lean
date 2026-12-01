import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PrefixFrequency
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.Prefix

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped SchwartzMap

abbrev WFCoprimePrefixLabel := ℕ × ℕ × ℕ × ℕ

 def wfCoprimePrefixLabels (T S K D : ℕ) (Aux : Finset ℕ) : Finset WFCoprimePrefixLabel :=
  ((Icc 1 D).filter (· ≤ K)) ×ˢ (Icc 1 T ×ˢ (Icc 1 S ×ˢ Aux))

 def wfCoprimePrefixLabelWeight (g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ))
    (l : WFCoprimePrefixLabel) : ℂ :=
  if l.1 ∣ l.2.1 ∧ l.1 ∣ l.2.2.1 then
    (ArithmeticFunction.moebius l.1 : ℂ) * squarefreeArithmeticFactor g l.2.2.1 *
      (if (l.2.1 * l.2.2.1, l.2.2.2) ∈ P then 1 else 0)
  else 0

 theorem wfCoprimePrefixSum_eq_labels (g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ))
    (T S K D : ℕ) (Aux : Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
      ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
        ∑ aux ∈ Aux, if (r * s, aux) ∈ P then F r s aux else 0 else 0) =
      ∑ l ∈ wfCoprimePrefixLabels T S K D Aux, wfCoprimePrefixLabelWeight g P l * F l.2.1 l.2.2.1 l.2.2.2 := by
  classical
  simp only [wfCoprimePrefixLabels, sum_product, wfCoprimePrefixLabelWeight, mul_sum, mul_ite, mul_zero]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  by_cases hdiv : d ∣ r ∧ d ∣ s
  · simp only [ite_eq_left hdiv, mul_sum]
    apply sum_congr rfl
    intro aux ha
    by_cases hp : (r * s, aux) ∈ P <;> simp only [hp, ite_true, ite_false, mul_zero, mul_one] <;> ring
  · simp only [ite_eq_right hdiv, zero_mul, sum_const_zero]

 theorem finite_label_window_exchange {ι : Type*} (E : Finset ι) (U V : Finset ℕ)
    (W : ι → ℂ) (ψ : ℕ → ℕ → ℂ) (β : ℕ → ℂ) (F : ι → ℕ → ℂ) :
    (∑ p ∈ U ×ˢ V, (β p.2 * ψ p.2 p.1) * ∑ l ∈ E, W l * F l (p.1 * p.2)) =
      ∑ l ∈ E, W l * ∑ v ∈ V, β v * ∑ u ∈ U, ψ v u * F l (u * v) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [sum_product, sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro u hu
  ring

attribute [local irreducible] sieveDimension M26 actualUnitLabelShortRow

 theorem unitWFCoprimePrefixPoint_eq_labels {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D m : ℕ) :
    unitWFCoprimePrefixPoint A e N hN f g P T S K D m =
      ∑ l ∈ wfCoprimePrefixLabels T S K D
        (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support),
        wfCoprimePrefixLabelWeight g P l *
          actualUnitLabelShortRow A e N hN f l.2.2.1 l.2.2.2 l.2.1 {1} (fun _ ↦ 1) m :=
  wfCoprimePrefixSum_eq_labels g P T S K D _ _

 theorem unitWFCoprimePrefixFrequency_eq_labels {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (g : ArithmeticFunction ℂ)
    (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (V : Finset ℕ) (β : ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    unitWFCoprimePrefixFrequency e N hN g P T S K D V β F =
      ∑ l ∈ wfCoprimePrefixLabels T S K D
        (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support),
        wfCoprimePrefixLabelWeight g P l * ∑ v ∈ V, β v * F l.2.2.1 l.2.2.2 l.2.1 v :=
  wfCoprimePrefixSum_eq_labels g P T S K D _ _

 def unitWFCoprimePrefixPhysical {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (U V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) : ℂ :=
  ∑ l ∈ wfCoprimePrefixLabels T S K D
      (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support),
    wfCoprimePrefixLabelWeight g P l * ∑ v ∈ V, β v * ∑ u ∈ U, ψ v u *
      actualUnitLabelShortRow A e N hN f l.2.2.1 l.2.2.2 l.2.1 {1} (fun _ ↦ 1) (u * v)

 theorem unitWFCoprimePrefixPhysical_eq_points {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (U V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) :
    unitWFCoprimePrefixPhysical A e N hN f g P T S K D U V β ψ =
      ∑ p ∈ U ×ˢ V, (β p.2 * ψ p.2 p.1) *
        unitWFCoprimePrefixPoint A e N hN f g P T S K D (p.1 * p.2) := by
  simp_rw [unitWFCoprimePrefixPoint_eq_labels]
  exact (finite_label_window_exchange _ U V _ (fun v u ↦ ψ v u) β _).symm

end

end Erdos287.PairPrimeMoment
