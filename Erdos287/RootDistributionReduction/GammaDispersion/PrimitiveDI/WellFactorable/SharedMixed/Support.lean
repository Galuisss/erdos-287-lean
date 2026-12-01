import Erdos287.RootDistributionReduction.GammaDispersion.MixedGlobal
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SubtypeSum

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap

theorem finite_nonzero_support_sum {ι γ : Type*} [Fintype ι] [AddCommMonoid γ]
    (C : ι → ℂ) (F : ι → γ) (hF : ∀ i, C i = 0 → F i = 0) :
    (∑ i : {i // C i ≠ 0}, F i.val) = ∑ i, F i := by
  calc
    _ = ∑ i ∈ (univ : Finset ι).filter (fun i ↦ C i ≠ 0), F i := by
      apply sum_bij (fun i _ ↦ i.val)
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, i.property⟩
      · intro i hi j hj he
        exact Subtype.ext he
      · intro i hi
        exact ⟨⟨i, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
      · intro i hi
        rfl
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro i hi hnot
      apply hF
      by_contra hc
      exact hnot (mem_filter.mpr ⟨hi, hc⟩)

theorem finite_root_pair_support_sum {ι : Type*} [Fintype ι] (C : ι → ℂ) (F : ι → ι → ℂ) :
    (∑ i : {i // C i ≠ 0}, ∑ z : {i // C i ≠ 0}, C i.val * star (C z.val) * F i.val z.val) =
      ∑ i, ∑ z, C i * star (C z) * F i z := by
  calc
    _ = ∑ i, ∑ z : {i // C i ≠ 0}, C i * star (C z.val) * F i z.val :=
      finite_nonzero_support_sum C
        (fun i ↦ ∑ z : {i // C i ≠ 0}, C i * star (C z.val) * F i z.val)
        (fun i hi ↦ by simp only [hi, zero_mul, sum_const_zero])
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      exact finite_nonzero_support_sum C (fun z ↦ C i * star (C z) * F i z)
        (fun z hz ↦ by simp only [hz, star_zero, mul_zero, zero_mul])

theorem finite_root_pair_mixed_nonzero_on_support {ι : Type*} [Fintype ι]
    (q c : ι → ℕ) [∀ i, NeZero (q i)] (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (ψ : ℕ → ℕ → 𝓢(ℝ, ℂ)) (Y : ℕ) (mode : Bool × Bool)
    (hmode : mode = (true, false) ∨ mode = (false, true)) {M B J D Q : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hD : 0 < D)
    (hc : ∀ i, (c i).Coprime (q i)) (hqQ : ∀ i, C i ≠ 0 → (q i : ℝ) ≤ Q)
    (hreal : ∀ m ∈ V, ∀ n ∈ V, ∀ x, star (ψ m n x) = ψ m n x)
    (hψ : ∀ m ∈ V, ∀ n ∈ V, ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ m n x = 0)
    (hbound : ∀ m ∈ V, ∀ n ∈ V, ∀ u ∈ Icc 0 Y, ‖ψ m n u‖ ≤ 1)
    (hI : ∀ m ∈ V, ∀ n ∈ V, (∫ x : ℝ, ‖ψ m n x‖) ≤ J)
    (htwo : ∀ m ∈ V, ∀ n ∈ V,
      M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ m n : ℝ → ℂ) x‖) ≤ M * B) :
    ‖∑' h : ℤ, if h = 0 then 0 else
      ∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
        β m * star (β n) * pairDispersionFrequency mode (ψ m n)
          (q i) (q z) (c i) (c z) m n h‖ ≤
      (4 * B * Q ^ 2 * D / M + ((Y : ℝ) + J) / D + 2 * Q) *
        (∑ i, ‖C i‖ * totientDivisorSquare (q i)) ^ (2 : ℕ) * (∑ m ∈ V, ‖β m‖) ^ (2 : ℕ) := by
  have he (h : ℤ) :
      (∑ i : {i // C i ≠ 0}, ∑ z : {i // C i ≠ 0}, C i.val * star (C z.val) *
        ∑ m ∈ V, ∑ n ∈ V, β m * star (β n) * pairDispersionFrequency mode (ψ m n)
          (q i.val) (q z.val) (c i.val) (c z.val) m n h) =
      ∑ i, ∑ z, C i * star (C z) * ∑ m ∈ V, ∑ n ∈ V,
        β m * star (β n) * pairDispersionFrequency mode (ψ m n) (q i) (q z) (c i) (c z) m n h :=
    finite_root_pair_support_sum C (fun i z ↦ ∑ m ∈ V, ∑ n ∈ V,
      β m * star (β n) * pairDispersionFrequency mode (ψ m n) (q i) (q z) (c i) (c z) m n h)
  have hmass : (∑ i : {i // C i ≠ 0}, ‖C i.val‖ * totientDivisorSquare (q i.val)) =
      ∑ i, ‖C i‖ * totientDivisorSquare (q i) :=
    finite_nonzero_support_sum C (fun i ↦ ‖C i‖ * totientDivisorSquare (q i))
      (fun i hi ↦ by simp only [hi, norm_zero, zero_mul])
  have hh := finite_root_pair_mixed_nonzero (fun i : {i // C i ≠ 0} ↦ q i.val)
    (fun i : {i // C i ≠ 0} ↦ c i.val) (fun i : {i // C i ≠ 0} ↦ C i.val) V β ψ Y mode hmode
    hM hB hJ hD (fun i ↦ hc i.val) (fun i ↦ hqQ i.val i.property) hreal hψ hbound hI htwo
  simpa only [he, hmass] using hh

end

end Erdos287.PairPrimeMoment
