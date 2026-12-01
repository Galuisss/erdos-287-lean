module

public import Erdos287.MaassPoincare.Fourier
public import Erdos287.MaassPoincare.BottomRows
public import Erdos287.MaassPoincare.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory

noncomputable section

lemma horocyclePoint_continuous {y : ℝ} (hy : 0 < y) :
    Continuous (fun x => horocyclePoint x y hy) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ))
  have he : (fun x : ℝ => (⟨x, y⟩ : ℂ)) =
      fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  fun_prop

lemma phase_continuous (n : ℤ) : Continuous (phase n) := by unfold phase; fun_prop

/-- The actual width-one Fourier coefficient of a function on the upper half-plane. -/
def fourierCoefficient (F : UpperHalfPlane → ℂ) (m : ℤ) {y : ℝ} (hy : 0 < y) : ℂ :=
  ∫ x in (0 : ℝ)..1, F (horocyclePoint x y hy) * phase (-m) x

/-- Only finitely many true cusp cosets contribute to a fixed horizontal Fourier coefficient. -/
lemma fourierCoefficient_term_hasFiniteSupport {N : ℕ} (hN : 0 < N) (n m : ℤ)
    (φ : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (Function.support (fun q : CuspCoset N => fourierCoefficient (term n φ q) m hy)).Finite := by
  let p := fun x => horocyclePoint x y hy
  have hK : IsCompact (p '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image (horocyclePoint_continuous hy)
  apply (finite_terms_on_compact hN n φ hb hcut hK).subset
  intro q hq
  by_contra hn
  apply hq
  change fourierCoefficient (term n φ q) m hy = 0
  unfold fourierCoefficient
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hzero : term n φ q (p x) = 0 := by
    by_contra he
    exact hn ⟨p x, he, ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩⟩
  change term n φ q (p x) * phase (-m) x = 0
  rw [hzero, zero_mul]

/-- The full bottom-row Fourier expansion is actually finitely supported at every positive height. -/
lemma fourierCoefficient_rows_hasFiniteSupport {N : ℕ} (hN : 0 < N) (n m : ℤ)
    (φ : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (Function.support (fun r : PrimitiveRow N =>
      fourierCoefficient (fun z => seed n φ ((matrixOfRow r).val • z)) m hy)).Finite := by
  apply Set.Finite.of_injOn (f := (primitiveRowEquiv N).symm)
    (t := Function.support (fun q : CuspCoset N => fourierCoefficient (term n φ q) m hy))
  · intro r hr
    exact hr
  · exact (primitiveRowEquiv N).symm.injective.injOn
  · exact fourierCoefficient_term_hasFiniteSupport hN n m φ hb hcut hy

/-- Exact termwise expansion of the actual Poincaré Fourier coefficient. Local finiteness supplies
all integrated absolute-convergence hypotheses on the horizontal segment. -/
lemma fourierCoefficient_series {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N n φ) m hy =
      ∑' q : CuspCoset N, fourierCoefficient (term n φ q) m hy := by
  let p := fun x => horocyclePoint x y hy
  have hp : Continuous p := horocyclePoint_continuous hy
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

/-- The Fourier expansion is indexed by every actual positive primitive level-`N` bottom row. -/
lemma fourierCoefficient_series_bottomRows {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N n φ) m hy =
      ∑' r : PrimitiveRow N,
        fourierCoefficient (fun z => seed n φ ((matrixOfRow r).val • z)) m hy := by
  rw [fourierCoefficient_series hN n m hφ hb hcut hy]
  exact ((primitiveRowEquiv N).symm.tsum_eq
    (fun q => fourierCoefficient (term n φ q) m hy)).symm

end

end Erdos287.MaassPoincare
