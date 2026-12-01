import Erdos287.ClassicalDI.TypeI.Prefix
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.Reindex

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset MeasureTheory SieveModel Erdos287.PairPrimeMoment
open scoped SchwartzMap

private theorem finite_prefix_exchange (D R S Q : Finset ℕ) (μ g : ℕ → ℂ)
    (P : ℕ → ℕ → Prop) [∀ r aux, Decidable (P r aux)] (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ s ∈ S, ∑ aux ∈ Q, ∑ r ∈ R, if P (r * s) aux then
      (g s * ∑ d ∈ D, if d ∣ r ∧ d ∣ s then μ d else 0) * F r s aux else 0) =
      ∑ d ∈ D, μ d * ∑ r ∈ R, ∑ s ∈ S, if d ∣ r ∧ d ∣ s then
        g s * ∑ aux ∈ Q, if P (r * s) aux then F r s aux else 0 else 0 := by
  classical
  calc
    _ = ∑ s ∈ S, ∑ aux ∈ Q, ∑ r ∈ R, ∑ d ∈ D,
        μ d * g s * (if d ∣ r ∧ d ∣ s then if P (r * s) aux then F r s aux else 0 else 0) := by
      apply sum_congr rfl
      intro s hs
      apply sum_congr rfl
      intro aux ha
      apply sum_congr rfl
      intro r hr
      by_cases hp : P (r * s) aux
      · simp only [ite_eq_left hp, mul_sum, sum_mul]
        apply sum_congr rfl
        intro d hd
        split_ifs <;> ring
      · simp only [ite_eq_right hp, mul_zero, ite_self, sum_const_zero]
    _ = ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ S, ∑ aux ∈ Q,
        μ d * g s * (if d ∣ r ∧ d ∣ s then if P (r * s) aux then F r s aux else 0 else 0) := by
      simp_rw [sum_comm (s := R) (t := D)]
      simp_rw [sum_comm (s := Q) (t := D)]
      rw [sum_comm (s := S) (t := D)]
      apply sum_congr rfl
      intro d hd
      simp_rw [sum_comm (s := Q) (t := R)]
      rw [sum_comm (s := S) (t := R)]
    _ = _ := by
      simp only [mul_sum]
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
        split_ifs <;> ring
      · simp only [ite_eq_right hdiv, mul_zero, sum_const_zero]

attribute [local irreducible] M0 sieveDimension Erdos287.M26 Erdos287.sieveDimension

theorem firstPrefixLabels_sum_eq_moebius {n : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ) (F : FirstLabel → ℂ) :
    (∑ l ∈ firstPrefixLabels e N hN P T S, firstPrefixWeight g K D l * F l) =
      ∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
          ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
            if (r * s, aux) ∈ P then F (s, (aux, r)) else 0 else 0 := by
  classical
  unfold firstPrefixLabels firstPrefixWeight
  conv_lhs =>
    rw [sum_filter]
    simp only [sum_product]
  exact finite_prefix_exchange ((Icc 1 D).filter (· ≤ K)) (Icc 1 T) (Icc 1 S)
    (retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support)
    (fun d => (ArithmeticFunction.moebius d : ℂ)) (squarefreeArithmeticFactor g)
    (fun q aux => (q, aux) ∈ P) (fun r s aux => F (s, (aux, r)))

theorem actualFirstPrefixPrincipal_eq_moebius_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ)) (H : FirstLabel → ℝ) :
    actualFirstPrefixPrincipal A e N hN f g P T S K D V β ψ H =
      ∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
          ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
            if (r * s, aux) ∈ P then ∑ v ∈ V, β v *
              actualFirstPrincipal A e N hN f (ψ v) (H (s, (aux, r))) s aux r v else 0
        else 0 := by
  classical
  unfold actualFirstPrefixPrincipal actualFirstPrincipalSum
  exact firstPrefixLabels_sum_eq_moebius e N hN g P T S K D _

def actualFirstPrefixFourier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (order : ℕ) (M twist : ℝ) (H : FirstLabel → ℝ) : ℂ :=
  actualFirstFourierSum A e N hN f (firstPrefixLabels e N hN P T S)
    (firstPrefixWeight g K D) V β order M twist H

theorem actualFirstPrefixFourier_eq_moebius_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (order : ℕ) (M twist : ℝ) (H : FirstLabel → ℝ) :
    actualFirstPrefixFourier A e N hN f g P T S K D V β order M twist H =
      ∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ Icc 1 T, ∑ s ∈ Icc 1 S, if d ∣ r ∧ d ∣ s then squarefreeArithmeticFactor g s *
          ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
            if (r * s, aux) ∈ P then ∑ v ∈ V, β v *
              actualFirstFourierModel A e N hN f order M twist (H (s, (aux, r))) s aux r v else 0
        else 0 := by
  classical
  unfold actualFirstPrefixFourier actualFirstFourierSum
  exact firstPrefixLabels_sum_eq_moebius e N hN g P T S K D _

theorem actualFirstPrefixFourier_eq_scaled_rows {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ) (order : ℕ) (M twist : ℝ) (H : FirstLabel → ℝ) :
    actualFirstPrefixFourier A e N hN f g P T S K D V β order M twist H =
      ∑ d ∈ (Icc 1 D).filter (· ≤ K), (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ Icc 1 (T / d), ∑ s ∈ Icc 1 (S / d), squarefreeArithmeticFactor g (d * s) *
          ∑ aux ∈ retainedLabelCarrier (SieveModel.markedCoefficients e N hN).support,
            if ((d * r) * (d * s), aux) ∈ P then ∑ v ∈ V, β v *
              actualFirstFourierModel A e N hN f order M twist (H (d * s, (aux, d * r)))
                (d * s) aux (d * r) v else 0 := by
  classical
  rw [actualFirstPrefixFourier_eq_moebius_rows]
  apply sum_congr rfl
  intro d hd
  apply congrArg (fun z : ℂ => (ArithmeticFunction.moebius d : ℂ) * z)
  exact sum_positive_common_multiples T S d (mem_Icc.mp (mem_filter.mp hd).1).1 _

theorem actualFirstPrefixPrincipal_profile_mellin {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N)
    (f g : ArithmeticFunction ℂ) (P : Finset (ℕ × ℕ)) (T S K D : ℕ)
    (V : Finset ℕ) (hV : ∀ v ∈ V, 0 < v) (β : ℕ → ℂ) (ψ : ℕ → 𝓢(ℝ, ℂ))
    (H : FirstLabel → ℝ) (order : ℕ) (g₁ g₂ : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M)
    (hψ : ∀ v ∈ V, ∀ u : ℝ, ψ v u = DICutoff.schwartzPhi order (u / M) *
      g₁ (Real.log u) * star (g₂ (Real.log (u * v)))) :
    actualFirstPrefixPrincipal A e N hN f g P T S K D V β ψ H =
      ∫ p : ℝ × ℝ, productWindowMellinKernel g₁ g₂ M 1 1 p.1 p.2 *
        actualFirstPrefixFourier A e N hN f g P T S K D V
          (fun v => β v * star (physicalLogPhase (2 * Real.pi * p.2) v)) order M
          (2 * Real.pi * (p.1 - p.2)) H ∂(MeasureTheory.volume.prod MeasureTheory.volume) :=
  actualFirstPrincipalSum_profile_mellin A e N hN f (firstPrefixLabels e N hN P T S)
    (firstPrefixWeight g K D) V hV β ψ H order g₁ g₂ hM hψ

end
end Erdos287.ClassicalDI.TypeI
