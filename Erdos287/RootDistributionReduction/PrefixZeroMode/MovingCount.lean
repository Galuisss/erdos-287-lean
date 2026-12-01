import Erdos287.RootDistributionReduction.PrefixZeroMode.UnitSchwartzPoisson
import Erdos287.RootDistributionReduction.PrefixZeroMode.PairWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap FourierTransform

theorem finite_product_window_square (U V₁ V₂ : Finset ℕ) (φ : ℕ → ℂ)
    (w₁ w₂ : ℕ → ℕ → ℝ) (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℕ → ℂ) :
    (∑ u ∈ U, φ u * ((∑ m ∈ V₁, (w₁ u m : ℂ) * a m * K₁ u m) *
      star (∑ n ∈ V₂, (w₂ u n : ℂ) * b n * K₂ u n))) =
      ∑ m ∈ V₁, ∑ n ∈ V₂, a m * star (b n) *
        ∑ u ∈ U, φ u * (w₁ u m : ℂ) * (w₂ u n : ℂ) * (K₁ u m * star (K₂ u n)) := by
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, mul_sum, sum_mul]
  conv_lhs => arg 2; ext u; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro u hu
  ring

def productWindowUnitPairCount (rPhi r Y : ℕ) (M w₁ L₁ R₁ w₂ L₂ R₂ : ℝ)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 0 Y, (DICutoff.phi rPhi ((u : ℝ) / M) : ℂ) *
    (unitShortColumn V₁ (smoothProductWindowCoefficient r w₁ L₁ R₁ u β₁) q₁ c₁ u *
      star (unitShortColumn V₂ (smoothProductWindowCoefficient r w₂ L₂ R₂ u β₂) q₂ c₂ u))

theorem productWindowUnitPairCount_eq_singletons (rPhi r Y : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    productWindowUnitPairCount rPhi r Y M w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      ∑ m ∈ V₁, ∑ n ∈ V₂, β₁ m * star (β₂ n) *
        ∑ u ∈ Icc 0 Y, pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n u *
          (unitShortColumn {m} (fun _ ↦ 1) q₁ c₁ u * star (unitShortColumn {n} (fun _ ↦ 1) q₂ c₂ u)) := by
  unfold productWindowUnitPairCount
  simp only [unitShortColumn, smoothProductWindowCoefficient]
  rw [finite_product_window_square]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  congr 1
  apply sum_congr rfl
  intro u hu
  simp only [pairProductSchwartz_apply, sum_singleton, one_mul]

def productWindowUnitPairFrequency (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ m ∈ V₁, ∑ n ∈ V₂, β₁ m * star (β₂ n) *
    unitDoubleSchwartzFrequency (pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n)
      q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) h

theorem productWindowUnitPairFrequency_summable (rPhi r : ℕ) {M : ℝ} (hM : 0 < M)
    (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ) (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    Summable (productWindowUnitPairFrequency rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂) := by
  apply summable_sum
  intro m hm
  apply summable_sum
  intro n hn
  exact (unitDoubleSchwartzFrequency_summable _ q₁ q₂ c₁ c₂ hc₁ hc₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1)).mul_left _

theorem productWindowUnitPairCount_poisson (rPhi r Y : ℕ) {M : ℝ} (hM : 0 < M)
    (hY : 5 * M ≤ (Y : ℝ)) (w₁ L₁ R₁ w₂ L₂ R₂ : ℝ)
    (q₁ q₂ c₁ c₂ : ℕ) [NeZero q₁] [NeZero q₂] (hc₁ : c₁.Coprime q₁) (hc₂ : c₂.Coprime q₂)
    (V₁ V₂ : Finset ℕ) (β₁ β₂ : ℕ → ℂ) :
    productWindowUnitPairCount rPhi r Y M w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ =
      ∑' h : ℤ, productWindowUnitPairFrequency rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ q₁ q₂ c₁ c₂ V₁ V₂ β₁ β₂ h := by
  rw [productWindowUnitPairCount_eq_singletons rPhi r Y hM]
  let F := fun m n h ↦ β₁ m * star (β₂ n) *
    unitDoubleSchwartzFrequency (pairProductSchwartz rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n)
      q₁ q₂ c₁ c₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1) h
  have hs (m n : ℕ) : Summable (F m n) :=
    (unitDoubleSchwartzFrequency_summable _ q₁ q₂ c₁ c₂ hc₁ hc₂ {m} {n} (fun _ ↦ 1) (fun _ ↦ 1)).mul_left _
  calc
    _ = ∑ m ∈ V₁, ∑ n ∈ V₂, ∑' h : ℤ, F m n h := by
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      rw [unitDoubleSchwartz_poisson _ Y q₁ q₂ c₁ c₂ hc₁ hc₂]
      · dsimp only [F]
        rw [tsum_mul_left]
      · exact pairProductSchwartz_zero rPhi r hM w₁ L₁ R₁ w₂ L₂ R₂ m n Y hY
    _ = ∑ m ∈ V₁, ∑' h : ℤ, ∑ n ∈ V₂, F m n h := by
      apply sum_congr rfl
      intro m hm
      exact (Summable.tsum_finsetSum (fun n hn ↦ hs m n)).symm
    _ = _ := (Summable.tsum_finsetSum (fun m hm ↦ summable_sum (fun n hn ↦ hs m n))).symm

end

end Erdos287.PairPrimeMoment
