module

public import Erdos287.MaassPoincare.HeightPairing
public import Erdos287.MaassPoincare.FiniteModuli

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

/-- The explicit geometric Fourier kernel in real coordinates, available at every real height. -/
def rationalGeometricKernel (n m : ℤ) (φ : ℝ → ℂ) (c y t : ℝ) : ℂ :=
  φ (y / (c ^ 2 * (t ^ 2 + y ^ 2))) *
    phase n (-t / (c ^ 2 * (t ^ 2 + y ^ 2))) * phase (-m) t

lemma geometricFourierKernel_eq_rational (n m : ℤ) (φ : ℝ → ℂ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    geometricFourierKernel n m φ c hc hy t = rationalGeometricKernel n m φ c y t :=
  geometricFourierKernel_explicit n m φ c hc hy t

/-- The actual two-variable off-diagonal Gram integrand. -/
def gramKernel (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) (p : ℝ × ℝ) : ℂ :=
  (1 / p.1 ^ 2 : ℝ) • (φ p.1 * conj (rationalGeometricKernel m n ψ (q : ℝ) p.1 p.2))

def gramBox (b B c : ℝ) : Set (ℝ × ℝ) :=
  Icc b B ×ˢ Icc (-(B / c + 1)) (B / c + 1)

lemma gramKernel_support {b B c : ℝ} (hb : 0 < b) (hc : 0 < c) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) (q : ℕ) [NeZero q]
    {p : ℝ × ℝ} (hp : gramKernel n m φ ψ q p ≠ 0) : p ∈ gramBox b B c := by
  have hφ : φ p.1 ≠ 0 := by
    intro hzero
    apply hp
    simp only [gramKernel, hzero, zero_mul, smul_zero]
  have hy := hφcut p.1 hφ
  have hypos : 0 < p.1 := hb.trans_le hy.1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  let D := (q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2)
  have hD : 0 < D := mul_pos (by positivity) (by nlinarith [sq_nonneg p.2, sq_pos_of_pos hypos])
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
      mul_nonneg (sq_nonneg (q : ℝ)) (sq_nonneg p.1)]
  have hsq : p.2 ^ 2 ≤ B / c := by
    apply (le_div_iff₀ hc).2
    nlinarith [mul_le_mul_of_nonneg_left hbase hc.le]
  have habs : |p.2| ≤ B / c + 1 := by
    have hB : 0 < B := hypos.trans_le hy.2
    nlinarith [sq_abs p.2, sq_nonneg (|p.2| - 1), div_nonneg hB.le hc.le]
  exact ⟨hy, abs_le.mp habs⟩

lemma continuousOn_gramKernel (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℕ) [NeZero q] {b : ℝ} (hb : 0 < b) (B c : ℝ) :
    ContinuousOn (gramKernel n m φ ψ q) (gramBox b B c) := by
  have hyne : ∀ p ∈ gramBox b B c, p.1 ^ 2 ≠ 0 := by
    intro p hp
    exact pow_ne_zero 2 (hb.trans_le hp.1.1).ne'
  have hDne : ∀ p ∈ gramBox b B c, (q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2) ≠ 0 := by
    intro p hp
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    exact mul_ne_zero (pow_ne_zero 2 hq) (by nlinarith [sq_nonneg p.2, sq_pos_of_pos (hb.trans_le hp.1.1)])
  unfold gramKernel rationalGeometricKernel phase
  fun_prop (disch := aesop)

/-- Both compact height supports make the actual Gram kernel globally integrable on the real plane. -/
lemma integrable_gramKernel (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℕ) [NeZero q] {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    Integrable (gramKernel n m φ ψ q) := by
  have hK : IsCompact (gramBox b B c) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn (gramKernel n m φ ψ q) (gramBox b B c) :=
    (continuousOn_gramKernel n m hφ hψ q hb B c).integrableOn_compact hK
  apply hi.integrable_of_forall_notMem_eq_zero
  intro p hp
  by_contra hne
  exact hp (gramKernel_support hb hc n m φ ψ hφcut hψcut q hne)

lemma integral_gramKernel_horizontal (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℕ) (y : ℝ) :
    (∫ t : ℝ, gramKernel n m φ ψ q (y, t)) =
      (1 / y ^ 2 : ℝ) • (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ (q : ℝ) y t)) := by
  unfold gramKernel
  dsimp only
  rw [integral_smul, integral_const_mul, integral_conj]

lemma integrable_gram_height (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (q : ℕ) [NeZero q] {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    Integrable (fun y => (1 / y ^ 2 : ℝ) •
      (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ (q : ℝ) y t))) := by
  have hi : Integrable (gramKernel n m φ ψ q) ((volume : Measure ℝ).prod volume) :=
    integrable_gramKernel n m hφ hψ q hb hc hφcut hψcut
  have hh := hi.integral_prod_left
  simpa only [integral_gramKernel_horizontal] using hh

end

end Erdos287.MaassPoincare
