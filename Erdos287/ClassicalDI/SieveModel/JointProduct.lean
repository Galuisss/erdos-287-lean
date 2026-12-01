import Erdos287.SinglePrimeMoment.SmallJointWeight

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset SinglePrimeMoment MaynardSieve

def productCoefficients {n : ℕ} (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) :
    ((Fin n → ℕ) × ℕ) →₀ ℝ := by
  classical
  exact Finsupp.onFinset (lam.support ×ˢ rho.support) (fun x => lam x.1 * rho x.2) (by
    intro x hx
    exact mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp hx).1,
      Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp hx).2⟩)

@[simp] theorem productCoefficients_apply {n : ℕ}
    (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) (x : (Fin n → ℕ) × ℕ) :
    productCoefficients lam rho x = lam x.1 * rho x.2 := rfl

theorem productCoefficients_support {n : ℕ}
    (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) :
    (productCoefficients lam rho).support = lam.support ×ˢ rho.support := by
  classical
  ext x
  simp only [Finsupp.mem_support_iff, productCoefficients_apply, mul_ne_zero_iff, mem_product]

def jointProductCoefficients {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) : (Fin k → ℕ) →₀ ℝ :=
  Finsupp.mapDomain (extendSmallDivisor e) (productCoefficients lam rho)

@[simp] theorem jointProductCoefficients_apply_extend {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) (x : (Fin n → ℕ) × ℕ) :
    jointProductCoefficients e lam rho (extendSmallDivisor e x) = lam x.1 * rho x.2 := by
  rw [jointProductCoefficients, Finsupp.mapDomain_apply_of_injective (extendSmallDivisor_injective e)]
  rfl

theorem jointProductCoefficients_support {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) :
    (jointProductCoefficients e lam rho).support =
      (lam.support ×ˢ rho.support).image (extendSmallDivisor e) := by
  rw [jointProductCoefficients, Finsupp.mapDomain_support_of_injective (extendSmallDivisor_injective e),
    productCoefficients_support]

def divisorPolynomial (rho : ℕ →₀ ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ rho.support with d ∣ m, rho d

theorem divisorPolynomial_prime_eq_one (rho : ℕ →₀ ℝ) {p : ℕ} (hp : p.Prime)
    (hone : rho 1 = 1) (hpzero : rho p = 0) : divisorPolynomial rho p = 1 := by
  classical
  unfold divisorPolynomial
  rw [sum_filter, sum_eq_single 1]
  · simp only [one_dvd, ite_true, hone]
  · intro d hd hne
    apply ite_eq_right_iff.mpr
    intro hdiv
    obtain h | h := (Nat.dvd_prime hp).mp hdiv
    · exact (hne h).elim
    · exact h.symm ▸ hpzero
  · intro hnot
    exact (hnot (Finsupp.mem_support_iff.mpr (by rw [hone]; norm_num))).elim

theorem jointProduct_divisorSum {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) (r : ℕ) :
    divisorSum A.primeSlopes (jointProductCoefficients e lam rho) r =
      retainedDivisorSum A e lam r * divisorPolynomial rho (A.primeForm (e (.inl 1)) r) := by
  classical
  have he : divisorSum A.primeSlopes (jointProductCoefficients e lam rho) r =
      ∑ x ∈ lam.support ×ˢ rho.support,
        if ∀ i, extendSmallDivisor e x i ∣ A.primeForm i r then lam x.1 * rho x.2 else 0 := by
    rw [divisorSum, jointProductCoefficients_support, sum_filter]
    rw [sum_image (extendSmallDivisor_injective e).injOn]
    apply sum_congr rfl
    intro x _
    rw [jointProductCoefficients_apply_extend]
    simp only [IntegerTemplate.affineForm_primeSlopes]
    rfl
  rw [he, sum_product]
  unfold retainedDivisorSum divisorPolynomial
  simp only [sum_filter]
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  simp only [extendSmallDivisor_dvd_iff]
  by_cases hd : ∀ j, d j ∣ A.primeForm (e (.inr j)) r <;>
    by_cases ha : a ∣ A.primeForm (e (.inl 1)) r <;> simp [hd, ha]

theorem jointProduct_maynardWeight {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) (r : ℕ) :
    A.maynardWeight (jointProductCoefficients e lam rho) r =
      (retainedDivisorSum A e lam r) ^ 2 * divisorPolynomial rho (A.primeForm (e (.inl 1)) r) ^ 2 := by
  unfold IntegerTemplate.maynardWeight MaynardSieve.squareWeight
  rw [jointProduct_divisorSum]
  exact mul_pow _ _ 2

theorem jointProduct_support_bounds {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ) {N α β : ℝ} (hN : 0 < N)
    (hlam : ∀ d ∈ lam.support, (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ N ^ α)
    (hrho : ∀ a ∈ rho.support, 0 < a ∧ (a : ℝ) ≤ N ^ β)
    {d : Fin k → ℕ} (hd : d ∈ (jointProductCoefficients e lam rho).support) :
    (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ N ^ (α + β) ∧ d (e (.inl 0)) = 1 := by
  rw [jointProductCoefficients_support] at hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
  obtain ⟨hxl, hxr⟩ := mem_product.mp hx
  obtain ⟨hlp, hlb⟩ := hlam x.1 hxl
  obtain ⟨hrp, hrb⟩ := hrho x.2 hxr
  refine ⟨?_, ?_, extendSmallDivisor_first e x⟩
  · intro i
    obtain ⟨u, rfl⟩ := e.surjective i
    cases u with
    | inl b =>
      fin_cases b
      · simp [extendSmallDivisor]
      · simpa [extendSmallDivisor] using hrp
    | inr j => simpa only [extendSmallDivisor_retained] using hlp j
  · rw [extendSmallDivisor_prod, Nat.cast_mul]
    calc
      _ ≤ N ^ β * N ^ α := mul_le_mul hrb hlb (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring

theorem abs_jointProductCoefficients_le_one {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (lam : (Fin n → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ)
    (hlam : ∀ d, |lam d| ≤ 1) (hrho : ∀ a, |rho a| ≤ 1) (d : Fin k → ℕ) :
    |jointProductCoefficients e lam rho d| ≤ 1 := by
  classical
  by_cases hd : d ∈ (jointProductCoefficients e lam rho).support
  · rw [jointProductCoefficients_support] at hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    rw [jointProductCoefficients_apply_extend, abs_mul]
    exact (mul_le_mul (hlam x.1) (hrho x.2) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [Finsupp.notMem_support_iff.mp hd, abs_zero]
    norm_num

theorem divisorSum_eq_marked_at_pair_primes {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin k → ℕ) →₀ ℝ) (r : ℕ) (K : ℝ)
    (hcoords : ∀ d ∈ lam.support, ∀ i, (d i : ℝ) ≤ K)
    (hp : (A.primeForm (e (.inl 0)) r).Prime) (hq : (A.primeForm (e (.inl 1)) r).Prime)
    (hpK : K < A.primeForm (e (.inl 0)) r) (hqK : K < A.primeForm (e (.inl 1)) r) :
    divisorSum A.primeSlopes lam r =
      retainedDivisorSum A e (SinglePrimeMoment.markedCoefficients e lam) r := by
  classical
  have hmarked (d : Fin k → ℕ) (hd : d ∈ lam.support)
      (hdiv : ∀ i, d i ∣ A.primeForm i r) : ∀ b : Fin 2, d (e (.inl b)) = 1 := by
    have h0 := (Nat.dvd_prime hp).mp (hdiv (e (.inl 0)))
    have h1 := (Nat.dvd_prime hq).mp (hdiv (e (.inl 1)))
    have h0' : d (e (.inl 0)) = 1 := h0.resolve_right (by
      intro heq
      have hh := hcoords d hd (e (.inl 0))
      rw [heq] at hh
      exact (not_le_of_gt hpK) hh)
    have h1' : d (e (.inl 1)) = 1 := h1.resolve_right (by
      intro heq
      have hh := hcoords d hd (e (.inl 1))
      rw [heq] at hh
      exact (not_le_of_gt hqK) hh)
    exact Fin.forall_fin_two.mpr ⟨h0', h1'⟩
  symm
  unfold retainedDivisorSum divisorSum
  simp only [IntegerTemplate.affineForm_primeSlopes]
  apply sum_bij (fun d _ => extendDivisor e d)
  · intro d hd
    obtain ⟨hds, hdd⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨(markedCoefficients_mem_support e lam d).mp hds, ?_⟩
    intro i
    obtain ⟨u, rfl⟩ := e.surjective i
    cases u with
    | inl b => simp only [extendDivisor_marked, one_dvd]
    | inr j => simpa only [extendDivisor_retained] using hdd j
  · intro d hd f hf heq
    exact extendDivisor_injective e heq
  · intro d hd
    obtain ⟨hds, hdd⟩ := mem_filter.mp hd
    let f := fun j => d (e (.inr j))
    have hext : extendDivisor e f = d := by
      funext i
      obtain ⟨u, rfl⟩ := e.surjective i
      cases u with
      | inl b => simpa only [extendDivisor_marked] using (hmarked d hds hdd b).symm
      | inr j => simp only [extendDivisor_retained]; rfl
    refine ⟨f, mem_filter.mpr ⟨?_, fun j => hdd _⟩, hext⟩
    rw [markedCoefficients_mem_support, hext]
    exact hds
  · intro d _
    exact markedCoefficients_apply e lam d

theorem jointProduct_weight_eq_at_pair_primes {k n : ℕ} (A : IntegerTemplate k)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin k → ℕ) →₀ ℝ) (rho : ℕ →₀ ℝ)
    (r : ℕ) (K : ℝ) (hcoords : ∀ d ∈ lam.support, ∀ i, (d i : ℝ) ≤ K)
    (hp : (A.primeForm (e (.inl 0)) r).Prime) (hq : (A.primeForm (e (.inl 1)) r).Prime)
    (hpK : K < A.primeForm (e (.inl 0)) r) (hqK : K < A.primeForm (e (.inl 1)) r)
    (hone : rho 1 = 1) (hpzero : rho (A.primeForm (e (.inl 1)) r) = 0) :
    A.maynardWeight (jointProductCoefficients e (SinglePrimeMoment.markedCoefficients e lam) rho) r =
      A.maynardWeight lam r := by
  rw [jointProduct_maynardWeight, divisorPolynomial_prime_eq_one rho hq hone hpzero, one_pow, mul_one,
    ← divisorSum_eq_marked_at_pair_primes A e lam r K hcoords hp hq hpK hqK]
  rfl

end

end Erdos287.ClassicalDI.SieveModel
