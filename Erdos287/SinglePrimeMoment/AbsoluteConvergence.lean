import Erdos287.SinglePrimeMoment.MellinKernel

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients MaynardSieve ZeroMomentMellin

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A uniform positive majorant for all marked prime states. -/
def primeStateMajorant (ε : ℝ) (p : ℕ) {k : ℕ} (v : PrimeState k) : ℝ :=
  if v = .absent then 1 else 2 * (p : ℝ) ^ (-1 - ε)

theorem primeStateMajorant_nonneg (ε : ℝ) (p : ℕ) {k : ℕ} (v : PrimeState k) :
    0 ≤ primeStateMajorant ε p v := by unfold primeStateMajorant; split_ifs <;> positivity

theorem primeStateMajorant_mass_summable (k W : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (nonzeroStateMass (fun (p : OutsidePrime W) (v : PrimeState k) ↦ primeStateMajorant ε p v)) := by
  have hs : Summable (fun p : OutsidePrime W ↦ 2 * (Fintype.card (PrimeState k) : ℝ) * ((p : ℕ) : ℝ) ^ (-1 - ε)) :=
    (((Real.summable_nat_rpow.mpr (by linarith) :
      Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - ε))).mul_left (2 * (Fintype.card (PrimeState k) : ℝ))).comp_injective
        Subtype.val_injective)
  apply hs.of_nonneg_of_le
  · intro p
    exact Finset.sum_nonneg fun v _ ↦ primeStateMajorant_nonneg ε p v
  · intro p
    unfold nonzeroStateMass
    calc
      _ ≤ ∑ _v : PrimeState k, 2 * ((p : ℕ) : ℝ) ^ (-1 - ε) := by
        calc
          _ = ∑ _v ∈ (Finset.univ.erase 0 : Finset (PrimeState k)), 2 * ((p : ℕ) : ℝ) ^ (-1 - ε) := by
            apply Finset.sum_congr rfl
            intro v hv
            have hv0 : v ≠ .absent := (Finset.mem_erase.mp hv).1
            simp [primeStateMajorant, hv0]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = _ := by simp; ring

theorem primeStateMajorant_products_summable (k W : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (realDecorationProduct (fun (p : OutsidePrime W) (v : PrimeState k) ↦ primeStateMajorant ε p v)) :=
  realDecorationProduct_summable _ (fun p ↦ by change primeStateMajorant ε p .absent = 1; simp [primeStateMajorant])
    (fun p v ↦ primeStateMajorant_nonneg ε p v) (primeStateMajorant_mass_summable k W hε)

theorem oneDivisorFactor_norm_prime {p : ℕ} (hp : p.Prime) {N : ℝ} (_hN : 1 < N) (s : ℝ) :
    ‖oneDivisorFactor N p s‖ = (p : ℝ) ^ (-(Real.log N)⁻¹) := by
  rw [oneDivisorFactor, norm_mul]
  simp only [ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one, norm_neg, norm_one, one_mul]
  rw [mellinExponential_norm, Real.rpow_def_of_pos (by exact_mod_cast hp.pos)]
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem primeStateWeight_norm_le {k : ℕ} {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : 1 < N)
    (i : Fin k) (v : PrimeState k) (s t : Fin k → ℝ) :
    ‖primeStateWeight N i p v s t‖ ≤ primeStateMajorant (Real.log N)⁻¹ p v := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hε : 0 < (Real.log N)⁻¹ := inv_pos.mpr (Real.log_pos hN)
  have hpow : (p : ℝ) ^ (-(Real.log N)⁻¹) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hpR (by linarith)
  have hden : 0 < (p : ℝ) - 1 := by linarith
  have hinv : 1 / ((p : ℝ) - 1) ≤ 2 / p := by
    apply (div_le_div_iff₀ hden (by positivity : (0 : ℝ) < p)).mpr
    nlinarith
  have hscale : (p : ℝ) ^ (-(Real.log N)⁻¹) / ((p : ℝ) - 1) ≤
      2 * (p : ℝ) ^ (-1 - (Real.log N)⁻¹) := by
    calc
      _ ≤ (p : ℝ) ^ (-(Real.log N)⁻¹) * (2 / p) := by
        simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (p : ℝ) ^ (-(Real.log N)⁻¹))
      _ = _ := by
        rw [show -1 - (Real.log N)⁻¹ = -(Real.log N)⁻¹ - 1 by ring,
          Real.rpow_sub (by exact_mod_cast hp.pos), Real.rpow_one]
        ring
  have hnormden : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hden.le]
  cases v with
  | absent => simp [primeStateWeight, primeStateMajorant]
  | left j =>
    simp only [primeStateWeight, primeStateMajorant, reduceCtorEq, ite_false]
    split_ifs
    · simpa only [stateNumerator, norm_div, hnormden, oneDivisorFactor_norm_prime hp hN] using hscale
    · simpa only [norm_zero] using (by positivity : 0 ≤ 2 * (p : ℝ) ^ (-1 - (Real.log N)⁻¹))
  | right j =>
    simp only [primeStateWeight, primeStateMajorant, reduceCtorEq, ite_false]
    split_ifs
    · simpa only [stateNumerator, norm_div, hnormden, oneDivisorFactor_norm_prime hp hN] using hscale
    · simpa only [norm_zero] using (by positivity : 0 ≤ 2 * (p : ℝ) ^ (-1 - (Real.log N)⁻¹))
  | both j =>
    simp only [primeStateWeight, primeStateMajorant, reduceCtorEq, ite_false]
    split_ifs
    · rw [norm_div, stateNumerator, norm_mul, oneDivisorFactor_norm_prime hp hN,
        oneDivisorFactor_norm_prime hp hN, hnormden]
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hpow) hden.le).trans hscale
    · simpa only [norm_zero] using (by positivity : 0 ≤ 2 * (p : ℝ) ^ (-1 - (Real.log N)⁻¹))

theorem primeDirichletTerm_assemble_norm_le {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {N : ℝ} (hN : 1 < N) (a : PrimeDecoration k (preSieveModulus U A.modulus)) (s t : Fin k → ℝ) :
    ‖primeDirichletTerm A U i N (assemble a) s t‖ ≤
      ((preSieveModulus U A.modulus).totient : ℝ)⁻¹ *
        realDecorationProduct (fun (p : OutsidePrime (preSieveModulus U A.modulus)) (v : PrimeState k) ↦
          primeStateMajorant (Real.log N)⁻¹ p v) a := by
  rw [primeDirichletTerm_assemble_product, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [decorationProduct, realDecorationProduct, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ primeStateWeight_norm_le p.property.1 hN i (a p) s t)

theorem primeDirichletTerm_norm_summable {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i : Fin k)
    {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    Summable (fun x : (Fin k → ℕ) × (Fin k → ℕ) ↦ ‖primeDirichletTerm A U i N x s t‖) := by
  apply (assemble_injective.summable_iff (f := fun x ↦ ‖primeDirichletTerm A U i N x s t‖) ?_).mp
  · exact (((primeStateMajorant_products_summable k (preSieveModulus U A.modulus)
      (inv_pos.mpr (Real.log_pos hN))).mul_left ((preSieveModulus U A.modulus).totient : ℝ)⁻¹)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun a ↦ primeDirichletTerm_assemble_norm_le A U i hN a s t)
  · intro x hx
    have ht : primeDirichletTerm A U i N x s t = 0 := by
      by_contra h
      exact hx (primeDirichletTerm_nonzero_range A U i N h)
    simp only [ht, norm_zero]

end

end Erdos287.SinglePrimeMoment
