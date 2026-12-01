module

public import Erdos287.MaassPoincare.FourierExpansion
public import Erdos287.CuspNormalizer.Geometry

/-! Exact Fourier expansion of the actual Poincare series in any real normalized coordinate. -/

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped MatrixGroups

noncomputable section

lemma fourierCoefficient_translated_term_hasFiniteSupport {N : ℕ} (hN : 0 < N) (A : SL(2, ℝ)) (n m : ℤ)
    (φ : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (Function.support (fun q : CuspCoset N => fourierCoefficient (fun z => term n φ q (A • z)) m hy)).Finite := by
  let p := fun x => A • horocyclePoint x y hy
  have hK : IsCompact (p '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image ((continuous_const_smul A).comp (horocyclePoint_continuous hy))
  apply (finite_terms_on_compact hN n φ hb hcut hK).subset
  intro q hq
  by_contra hn
  apply hq
  change fourierCoefficient (fun z => term n φ q (A • z)) m hy = 0
  unfold fourierCoefficient
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hzero : term n φ q (p x) = 0 := by
    by_contra he
    exact hn ⟨p x, he, ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩⟩
  change term n φ q (p x) * phase (-m) x = 0
  rw [hzero, zero_mul]

lemma fourierCoefficient_translated_series {N : ℕ} (hN : 0 < N) (A : SL(2, ℝ)) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (fun z => series N n φ (A • z)) m hy =
      ∑' q : CuspCoset N, fourierCoefficient (fun z => term n φ q (A • z)) m hy := by
  let p := fun x => A • horocyclePoint x y hy
  have hp : Continuous p := (continuous_const_smul A).comp (horocyclePoint_continuous hy)
  have hK : IsCompact (p '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hp
  let hf := finite_terms_on_compact hN n φ hb hcut hK
  have hint : ∀ q : CuspCoset N,
      IntegrableOn (fun x => term n φ q (p x) * phase (-m) x) (Set.Ioc (0 : ℝ) 1) := by
    intro q
    have hc : Continuous (fun x => term n φ q (p x) * phase (-m) x) :=
      ((term_continuous n hφ q).comp hp).mul (phase_continuous _)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have habs : Summable (fun q : CuspCoset N =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖) := by
    apply summable_of_hasFiniteSupport
    change (Function.support (fun q : CuspCoset N =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖)).Finite
    apply hf.subset
    intro q hq
    by_contra hn
    apply hq
    change (∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖) = 0
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hzero : term n φ q (p x) = 0 := by
      by_contra he
      exact hn ⟨p x, he, ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩⟩
    simp only [hzero, zero_mul, norm_zero]
  simp only [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    (∫ x in Set.Ioc (0 : ℝ) 1, series N n φ (p x) * phase (-m) x) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ∑' q : CuspCoset N, term n φ q (p x) * phase (-m) x := by
      congr 1
      funext x
      exact (tsum_mul_right : (∑' q : CuspCoset N, term n φ q (p x) * phase (-m) x) =
        (∑' q : CuspCoset N, term n φ q (p x)) * phase (-m) x).symm
    _ = ∑' q : CuspCoset N, ∫ x in Set.Ioc (0 : ℝ) 1, term n φ q (p x) * phase (-m) x :=
      (integral_tsum_of_summable_integral_norm hint habs).symm

end

end Erdos287.MaassPoincare
