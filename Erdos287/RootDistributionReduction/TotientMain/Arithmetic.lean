import Erdos287.SinglePrimeMoment.RetainedArithmetic

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open MeasureTheory Filter BFMCoefficients ZeroMomentMellin SinglePrimeMoment KernelIntegrals EulerFactors MaynardSieve

def pairDensity {n : ℕ} (W : ℕ) (d f : Fin n → ℕ) : ℝ := by
  classical
  exact if CoprimeModuli W (fun j ↦ Nat.lcm (d j) (f j)) then
    1 / (W.totient * ∏ j, (Nat.lcm (d j) (f j)).totient : ℕ) else 0

def dirichletTerm {n : ℕ} (W : ℕ) (N : ℝ) (x : (Fin n → ℕ) × (Fin n → ℕ)) (s t : Fin n → ℝ) : ℂ :=
  (pairDensity W x.1 x.2 : ℂ) * divisorMellinFactor N x.1 s * divisorMellinFactor N x.2 t

theorem dirichletTerm_eq {n : ℕ} (W : ℕ) (N : ℝ) (x : (Fin n → ℕ) × (Fin n → ℕ)) (s t : Fin n → ℝ) :
    dirichletTerm W N x s t = if CoprimeModuli W (fun j ↦ Nat.lcm (x.1 j) (x.2 j)) then
      (W.totient : ℂ)⁻¹ * ∏ j, coordinateTotientTerm N (x.1 j) (x.2 j) (s j) (t j) else 0 := by
  classical
  unfold dirichletTerm pairDensity
  split_ifs
  · simp only [divisorMellinFactor, coordinateTotientTerm, oneDivisorFactor,
      Finset.prod_mul_distrib, Nat.cast_mul, Nat.cast_prod, div_eq_mul_inv, mul_inv_rev]
    push_cast
    simp only [Finset.prod_inv_distrib]
    ring
  · simp

theorem dirichletTerm_norm_le {n : ℕ} (W : ℕ) {N : ℝ} (hN : 1 < N)
    (x : (Fin n → ℕ) × (Fin n → ℕ)) (s t : Fin n → ℝ) :
    ‖dirichletTerm W N x s t‖ ≤ (W.totient : ℝ)⁻¹ * tupleTotientMajorant n (Real.log N)⁻¹ x := by
  classical
  rw [dirichletTerm_eq]
  split_ifs
  · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ coordinateTotientTerm_norm_le hN _ _ _ _)) (by positivity)
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (tupleTotientMajorant_nonneg _ _ _)

theorem dirichletTerm_nonzero_squarefree {n : ℕ} (W : ℕ) (N : ℝ)
    {x : (Fin n → ℕ) × (Fin n → ℕ)} {s t : Fin n → ℝ} (hx : dirichletTerm W N x s t ≠ 0) :
    (∀ j, Squarefree (x.1 j)) ∧ (∀ j, Squarefree (x.2 j)) := by
  have hp := mul_ne_zero_iff.mp hx
  have hd := (mul_ne_zero_iff.mp hp.1).2
  have hf := hp.2
  constructor
  · intro j
    have ht := (Finset.prod_ne_zero_iff.mp hd) j (Finset.mem_univ j)
    apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    intro h
    exact (mul_ne_zero_iff.mp ht).1 (by simp [h])
  · intro j
    have ht := (Finset.prod_ne_zero_iff.mp hf) j (Finset.mem_univ j)
    apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    intro h
    exact (mul_ne_zero_iff.mp ht).1 (by simp [h])

theorem dirichletTerm_nonzero_range {n : ℕ} (W : ℕ) (N : ℝ)
    {x : (Fin n → ℕ) × (Fin n → ℕ)} {s t : Fin n → ℝ} (hx : dirichletTerm W N x s t ≠ 0) :
    x ∈ Set.range (assemble (k := n) (W := W)) := by
  classical
  have hpc : CoprimeModuli W (fun j ↦ Nat.lcm (x.1 j) (x.2 j)) := by
    rw [dirichletTerm_eq] at hx
    split_ifs at hx with hc
    · exact hc
    · exact (hx rfl).elim
  exact ⟨decode W x, assemble_decode x (dirichletTerm_nonzero_squarefree W N hx) hpc⟩

theorem dirichletTerm_assemble_product {n W : ℕ} (N : ℝ) (a : PrimeDecoration n W) (s t : Fin n → ℝ) :
    dirichletTerm W N (assemble a) s t = (W.totient : ℂ)⁻¹ *
      decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a := by
  classical
  rw [dirichletTerm_eq, ite_eq_left (assemble_coprimeModuli a), totientStateWeight_assemble_product]

theorem dirichletTerm_tsum_eulerProduct {n W : ℕ} {N : ℝ} (hN : 1 < N) (s t : Fin n → ℝ) :
    (∑' x, dirichletTerm W N x s t) = (W.totient : ℂ)⁻¹ *
      ∏' p : OutsidePrime W, primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) := by
  have ht : (∑' a : PrimeDecoration n W, dirichletTerm W N (assemble a) s t) = ∑' x, dirichletTerm W N x s t := by
    apply (assemble_injective (k := n) (W := W)).tsum_eq (f := fun x ↦ dirichletTerm W N x s t)
    intro x hx
    exact dirichletTerm_nonzero_range W N hx
  rw [← ht]
  simp_rw [dirichletTerm_assemble_product]
  rw [tsum_mul_left]
  congr 1
  exact (totientEuler_hasProd hN s t).tprod_eq.symm

def finiteMain {n : ℕ} (W : ℕ) (lam : (Fin n → ℕ) →₀ ℝ) : ℝ :=
  ∑ d ∈ lam.support, ∑ f ∈ lam.support, lam d * lam f * pairDensity W d f

end

end Erdos287.PairPrimeMoment.TotientMain
