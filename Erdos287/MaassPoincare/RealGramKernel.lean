module

public import Erdos287.MaassPoincare.GramKernel

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

/-- The actual two-variable off-diagonal Gram integrand. -/
def realGramKernel (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℝ) (p : ℝ × ℝ) : ℂ :=
  (1 / p.1 ^ 2 : ℝ) • (φ p.1 * conj (rationalGeometricKernel m n ψ q p.1 p.2))

lemma realGramKernel_support {b B c : ℝ} (hb : 0 < b) (hc : 0 < c) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) (q : ℝ) (hq : 1 ≤ q)
    {p : ℝ × ℝ} (hp : realGramKernel n m φ ψ q p ≠ 0) : p ∈ gramBox b B c := by
  have hφ : φ p.1 ≠ 0 := by
    intro hzero
    apply hp
    simp only [realGramKernel, hzero, zero_mul, smul_zero]
  have hy := hφcut p.1 hφ
  have hypos : 0 < p.1 := hb.trans_le hy.1
  have hq1 : (1 : ℝ) ≤ q := hq
  have hq2 : (1 : ℝ) ≤ q ^ 2 := by nlinarith
  let D := q ^ 2 * (p.2 ^ 2 + p.1 ^ 2)
  have hD : 0 < D := mul_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hq)) (by nlinarith [sq_nonneg p.2, sq_pos_of_pos hypos])
  have hψ : ψ (p.1 / D) ≠ 0 := by
    intro hzero
    apply hp
    change (1 / p.1 ^ 2 : ℝ) •
      (φ p.1 * conj (ψ (p.1 / D) * phase m (-p.2 / D) * phase (-n) p.2)) = 0
    rw [hzero, zero_mul, zero_mul, map_zero, mul_zero, smul_zero]
  have hden := (le_div_iff₀ hD).1 (hψcut _ hψ)
  have hbase : p.2 ^ 2 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (sq_nonneg p.2),
      mul_nonneg (sq_nonneg q) (sq_nonneg p.1)]
  have hsq : p.2 ^ 2 ≤ B / c := by
    apply (le_div_iff₀ hc).2
    nlinarith [mul_le_mul_of_nonneg_left hbase hc.le]
  have habs : |p.2| ≤ B / c + 1 := by
    have hB : 0 < B := hypos.trans_le hy.2
    nlinarith [sq_abs p.2, sq_nonneg (|p.2| - 1), div_nonneg hB.le hc.le]
  exact ⟨hy, abs_le.mp habs⟩

lemma continuousOn_realGramKernel (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℝ) (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b) (B c : ℝ) :
    ContinuousOn (realGramKernel n m φ ψ q) (gramBox b B c) := by
  have hyne : ∀ p ∈ gramBox b B c, p.1 ^ 2 ≠ 0 := by
    intro p hp
    exact pow_ne_zero 2 (hb.trans_le hp.1.1).ne'
  have hDne : ∀ p ∈ gramBox b B c, q ^ 2 * (p.2 ^ 2 + p.1 ^ 2) ≠ 0 := by
    intro p hp
    have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    exact mul_ne_zero (pow_ne_zero 2 hq0) (by nlinarith [sq_nonneg p.2, sq_pos_of_pos (hb.trans_le hp.1.1)])
  unfold realGramKernel rationalGeometricKernel phase
  fun_prop (disch := aesop)

/-- Compact seed supports give true Gram integrability for every real modulus at least one. -/
lemma integrable_realGramKernel (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℝ) (hq : 1 ≤ q) {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    Integrable (realGramKernel n m φ ψ q) := by
  have hK : IsCompact (gramBox b B c) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn (realGramKernel n m φ ψ q) (gramBox b B c) :=
    (continuousOn_realGramKernel n m hφ hψ q hq hb B c).integrableOn_compact hK
  apply hi.integrable_of_forall_notMem_eq_zero
  intro p hp
  by_contra hne
  exact hp (realGramKernel_support hb hc n m φ ψ hφcut hψcut q hq hne)

lemma integral_realGramKernel_horizontal (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℝ) (y : ℝ) :
    (∫ t : ℝ, realGramKernel n m φ ψ q (y, t)) =
      (1 / y ^ 2 : ℝ) • (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ q y t)) := by
  unfold realGramKernel
  dsimp only
  rw [integral_smul, integral_const_mul, integral_conj]

lemma integrable_realGram_height (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℝ) (hq : 1 ≤ q) {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    Integrable (fun y => (1 / y ^ 2 : ℝ) •
      (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ q y t))) := by
  have hi : Integrable (realGramKernel n m φ ψ q) ((volume : Measure ℝ).prod volume) :=
    integrable_realGramKernel n m hφ hψ q hq hb hc hφcut hψcut
  have hh := hi.integral_prod_left
  simpa only [integral_realGramKernel_horizontal] using hh

end

end Erdos287.MaassPoincare
