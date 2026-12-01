import Erdos287.RootDistributionReduction.TypeIISupport

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset TypeIIDeletions

theorem coprime_of_prime_support {F e W : ℕ} (he : e.Coprime W)
    (hF : ∀ p, p.Prime → p ∣ F → p ∣ W) : F.Coprime e := by
  apply Nat.coprime_of_dvd'
  intro p hp hpF hpe
  have hu : IsUnit p := Nat.coprime_iff_isRelPrime.mp he hpe (hF p hp hpF)
  exact isUnit_iff_dvd_one.mp hu

theorem templateRootDifference_coprime_preSieve {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j : Fin k)
    (hij : i ≠ j) {d : ℕ} (hd : d.Coprime (preSieveModulus U A.modulus)) :
    (templateRootDifference A i j).natAbs.Coprime d := by
  apply coprime_of_prime_support hd
  intro p hp hpd
  exact dvd_preSieveModulus_of_dvd A.modulus_pos.ne' hp
    (A.prime_dvd_int_slope_difference_dvd_modulus hp hij.symm (Int.natCast_dvd.mpr hpd))

theorem scaled_intercept_prime_dvd_modulus {k : ℕ} (A : IntegerTemplate k) (i j l : Fin k)
    (hil : i ≠ l) {p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ (scaledPrimeVariableIntercept A i j l).natAbs) : p ∣ A.modulus := by
  rw [scaledPrimeVariableIntercept, Int.natAbs_mul, Int.natAbs_natCast] at hdiv
  rcases hp.dvd_mul.mp hdiv with hj | hdiff
  · exact hj.trans (A.primeSlopes_dvd_modulus j)
  · exact A.prime_dvd_int_slope_difference_dvd_modulus hp hil (Int.natCast_dvd.mpr hdiff)

theorem scaled_root_affine_prime_dvd_modulus {k : ℕ} (A : IntegerTemplate k) (i j l : Fin k)
    (hjl : j ≠ l) {p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ ((A.primeSlopes l : ℤ) * templateRootDifference A i j +
      scaledPrimeVariableIntercept A i j l).natAbs) : p ∣ A.modulus := by
  have heq : (A.primeSlopes l : ℤ) * templateRootDifference A i j + scaledPrimeVariableIntercept A i j l =
      (A.primeSlopes i : ℤ) * ((A.primeSlopes j : ℤ) - A.primeSlopes l) := by
    unfold templateRootDifference scaledPrimeVariableIntercept primeVariableIntercept
    ring
  rw [heq, Int.natAbs_mul, Int.natAbs_natCast] at hdiv
  rcases hp.dvd_mul.mp hdiv with hi | hdiff
  · exact hi.trans (A.primeSlopes_dvd_modulus i)
  · exact A.prime_dvd_int_slope_difference_dvd_modulus hp hjl (Int.natCast_dvd.mpr hdiff)

theorem scaled_factors_coprime_preSieve {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (i j l : Fin k)
    (hil : i ≠ l) (hjl : j ≠ l) {e : ℕ} (he : e.Coprime (preSieveModulus U A.modulus)) :
    (A.primeSlopes l).Coprime e ∧
      (scaledPrimeVariableIntercept A i j l).natAbs.Coprime e ∧
      ((A.primeSlopes l : ℤ) * templateRootDifference A i j + scaledPrimeVariableIntercept A i j l).natAbs.Coprime e := by
  have hprime : ∀ p, p.Prime → p ∣ A.modulus → p ∣ preSieveModulus U A.modulus :=
    fun p hp hpD ↦ dvd_preSieveModulus_of_dvd A.modulus_pos.ne' hp hpD
  refine ⟨coprime_of_prime_support he (fun p hp hpl ↦ hprime p hp (hpl.trans (A.primeSlopes_dvd_modulus l))), ?_, ?_⟩
  · exact coprime_of_prime_support he (fun p hp hpi ↦ hprime p hp (scaled_intercept_prime_dvd_modulus A i j l hil hp hpi))
  · exact coprime_of_prime_support he (fun p hp hpr ↦ hprime p hp (scaled_root_affine_prime_dvd_modulus A i j l hjl hp hpr))

theorem retainedCRTLabelFiber_coprime {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (S : Finset (Fin n → ℕ)) {main m aux : ℕ} (hm : 1 ≤ m)
    {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : p ∈ retainedCRTLabelFiber A U e S main m aux) :
    aux.Coprime (preSieveModulus U A.modulus) ∧ main.Coprime (preSieveModulus U A.modulus) := by
  classical
  have h := mem_filter.mp hp
  have hroot := primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
    (extendDivisor e p.1) (extendDivisor e p.2) main m hm h.2.2.1 h.2.2.2
  have hret := (extendDivisor_lcm_root_iff A e p.1 p.2 _).mp hroot.2.2
  refine ⟨?_, (A.primeForm_coprime_preSieve_of_modEq hroot.1 (e (.inl 1))).of_dvd_left hroot.2.1⟩
  rw [← h.2.1]
  exact Nat.Coprime.prod_left (fun l hl ↦ (A.primeForm_coprime_preSieve_of_modEq hroot.1 (e (.inr l))).of_dvd_left (hret l))

theorem rootColumnCoefficient_coprime {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v)
    (hc : rootColumnCoefficient A U e lam f short u v aux r ≠ 0) :
    aux.Coprime (preSieveModulus U A.modulus) ∧ r.Coprime (preSieveModulus U A.modulus) ∧
      short.Coprime (preSieveModulus U A.modulus) := by
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A U e lam f short u v aux r hc).1
  have hh := retainedCRTLabelFiber_coprime A U e lam.support hm hp
  exact ⟨hh.1, hh.2.of_dvd_left (dvd_mul_right _ _), hh.2.of_dvd_left (dvd_mul_left _ _)⟩


theorem retained_fixed_factors_coprime {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) {d : ℕ} (hd : d.Coprime (preSieveModulus U A.modulus)) (l : Fin n) :
    (A.primeSlopes (e (.inr l))).Coprime d ∧
      (scaledPrimeVariableIntercept A (e (.inl 0)) (e (.inl 1)) (e (.inr l))).natAbs.Coprime d ∧
      ((A.primeSlopes (e (.inr l)) : ℤ) * templateRootDifference A (e (.inl 0)) (e (.inl 1)) +
        scaledPrimeVariableIntercept A (e (.inl 0)) (e (.inl 1)) (e (.inr l))).natAbs.Coprime d := by
  have hi : e (.inl 0) ≠ e (.inr l) := by intro hh; cases e.injective hh
  have hj : e (.inl 1) ≠ e (.inr l) := by intro hh; cases e.injective hh
  exact scaled_factors_coprime_preSieve A U _ _ _ hi hj hd

theorem scaledRootPairLabelCoefficient_coprime {k n : ℕ} {ι : Type*} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (f : ArithmeticFunction ℂ)
    (R : Region ι) {z : Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hc : scaledRootPairLabelCoefficient A U e lam f z d ≠ 0) :
    (∀ role, (d role).Coprime (preSieveModulus U A.modulus)) ∧ z.2.1.Coprime (preSieveModulus U A.modulus) := by
  have hsupport := scaledRootPairLabelCoefficient_support A U e lam f z d hc
  have hcols := rootPairLabelCoefficient_support A U e lam f _ _ _ _ d hsupport.2
  have h₁ := rootColumnCoefficient_coprime A U e lam f _ _ _ _ _
    (region_scaled_column_product_pos R hz _ hsupport.1 false) hcols.1
  have h₂ := rootColumnCoefficient_coprime A U e lam f _ _ _ _ _
    (region_scaled_column_product_pos R hz _ hsupport.1 true) hcols.2
  refine ⟨?_, h₁.2.2⟩
  rintro ⟨col, quo⟩
  cases col <;> cases quo
  · exact h₁.1
  · exact h₁.2.1
  · exact h₂.1
  · exact h₂.2.1

theorem retainedLabelCarrier_pos {n : ℕ} (S : Finset (Fin n → ℕ))
    (hS : ∀ d ∈ S, ∀ l, 0 < d l) {aux : ℕ} (haux : aux ∈ retainedLabelCarrier S) : 0 < aux := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
  have hpair := mem_product.mp hp
  apply prod_pos
  intro l hl
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hS p.1 hpair.1 l).ne' (hS p.2 hpair.2 l).ne')

def affineOverlapDivisors (W : ℕ) (N : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊N ^ (2 * sieveDelta)⌋₊).filter fun q ↦
    Squarefree q ∧ q.Coprime W ∧ Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) < (q : ℝ)

attribute [local irreducible] sieveDimension M26

theorem retained_merged_label_bound {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) {d f : Fin n → ℕ}
    (hd : d ∈ (sieveMarkedCoefficients e N hN).support) (hf : f ∈ (sieveMarkedCoefficients e N hN).support) :
    ((∏ l, Nat.lcm (d l) (f l) : ℕ) : ℝ) ≤ N ^ (2 * sieveDelta) := by
  obtain ⟨hdpos, hdprod⟩ := sieveMarkedCoefficients_support e hN hd
  obtain ⟨hfpos, hfprod⟩ := sieveMarkedCoefficients_support e hN hf
  have hnat : (∏ l, Nat.lcm (d l) (f l)) ≤ (∏ l, d l) * ∏ l, f l := by
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun l hl ↦ Nat.lcm_le_mul (hdpos l) (hfpos l))
  have hN0 : 0 < N := zero_lt_one.trans hN
  calc
    _ ≤ ((∏ l, d l : ℕ) : ℝ) * ((∏ l, f l : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ N ^ sieveDelta * N ^ sieveDelta := mul_le_mul hdprod hfprod (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem actual_rootColumnCoefficient_aux_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ)
    (hc : rootColumnCoefficient A (preSieveCutoff sieveDimension) e (sieveMarkedCoefficients e N hN) f short u v aux r ≠ 0) :
    (aux : ℝ) ≤ N ^ (2 * sieveDelta) := by
  classical
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A _ e _ f short u v aux r hc).1
  have hh := mem_filter.mp hp
  have hS := mem_product.mp hh.1
  rw [← hh.2.1]
  exact retained_merged_label_bound e hN hS.1 hS.2

theorem sieveTypeIILabelCoefficient_aux_bounds {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (z : Index) (d : LabelRole → ℕ) (hc : sieveTypeIILabelCoefficient A e N hN f z d ≠ 0) :
    (0 < d (false, false) ∧ (d (false, false) : ℝ) ≤ N ^ (2 * sieveDelta)) ∧
      (0 < d (true, false) ∧ (d (true, false) : ℝ) ≤ N ^ (2 * sieveDelta)) := by
  have hscaled := scaledRootPairLabelCoefficient_support A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N hN) f z d hc
  have hcols := rootPairLabelCoefficient_support A _ e (sieveMarkedCoefficients e N hN) f _ _ _ _ d hscaled.2
  have hpos : ∀ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N hN).support, 0 < aux :=
    fun aux haux ↦ retainedLabelCarrier_pos _ (fun d hd ↦ (sieveMarkedCoefficients_support e hN hd).1) haux
  exact ⟨⟨hpos _ (rootColumnCoefficient_aux_mem A _ e _ f _ _ _ _ _ hcols.1),
      actual_rootColumnCoefficient_aux_bound A e hN f _ _ _ _ _ hcols.1⟩,
    ⟨hpos _ (rootColumnCoefficient_aux_mem A _ e _ f _ _ _ _ _ hcols.2),
      actual_rootColumnCoefficient_aux_bound A e hN f _ _ _ _ _ hcols.2⟩⟩

theorem actual_affine_overlap_mem {n : ℕ} {ι : Type*} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (R : Region ι) {z : Index} (hz : z ∈ R.domain) (d : LabelRole → ℕ)
    (hc : sieveTypeIILabelCoefficient A e N hN f z d ≠ 0) (col : Bool) {q : ℕ}
    (hq : Squarefree q) (hdiv : q ∣ d (col, false))
    (hY : Real.exp ((Real.log N) ^ (1 / 16 : ℝ)) < (q : ℝ)) :
    q ∈ affineOverlapDivisors (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) N := by
  classical
  have hbounds := sieveTypeIILabelCoefficient_aux_bounds A e hN f z d hc
  have hbound : 0 < d (col, false) ∧ (d (col, false) : ℝ) ≤ N ^ (2 * sieveDelta) := by
    cases col
    · exact hbounds.1
    · exact hbounds.2
  have hcop := (scaledRootPairLabelCoefficient_coprime A (preSieveCutoff sieveDimension) e
    (sieveMarkedCoefficients e N hN) f R hz d hc).1 (col, false)
  have hqbound : (q : ℝ) ≤ N ^ (2 * sieveDelta) :=
    (by exact_mod_cast Nat.le_of_dvd hbound.1 hdiv : (q : ℝ) ≤ d (col, false)).trans hbound.2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hq.ne_zero, Nat.le_floor hqbound⟩,
    hq, hcop.of_dvd_left hdiv, hY⟩

theorem affineOverlapDivisors_bound (W : ℕ) {N : ℝ} (hN : 1 ≤ N) {q : ℕ}
    (hq : q ∈ affineOverlapDivisors W N) : (q : ℝ) ≤ N ^ (2 * sieveDelta) := by
  classical
  have hmem := mem_filter.mp hq
  exact (by exact_mod_cast (mem_Icc.mp hmem.1).2 : (q : ℝ) ≤ ⌊N ^ (2 * sieveDelta)⌋₊).trans
    (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hN) _))

theorem affineOverlapDivisors_subset (W : ℕ) {N : ℝ} (hN : 1 ≤ N) :
    affineOverlapDivisors W N ⊆ Icc 1 ⌊N ^ (3 : ℕ)⌋₊ := by
  classical
  intro q hq
  have hmem := mem_filter.mp hq
  refine mem_Icc.mpr ⟨(mem_Icc.mp hmem.1).1, Nat.le_floor ?_⟩
  exact (affineOverlapDivisors_bound W hN hq).trans
    ((Real.rpow_le_rpow_of_exponent_le hN (by norm_num [sieveDelta] : 2 * sieveDelta ≤ (3 : ℝ))).trans_eq
      (Real.rpow_natCast N 3))

section

variable {n : ℕ} (A : IntegerTemplate sieveDimension)
  (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
  (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) (N : ℝ)
  (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (c a b : ℕ)
  (hS8 : 8 ≤ (2 : ℝ) ^ b)
  (hVM : (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c)
  (hSV : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a)
  (hsep : N ^ AffineDivisorMean.b5Tau / 16 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ b)
  (hprod : (2 * (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) * (2 : ℝ) ^ (a + 1) ≤ N ^ (2 : ℕ))
  (hVj : A.primeSlopes (e (.inl 1)) ≤ 2 ^ a)

local notation "R" => actualTypeIIRegion A e hD N hN c a b hS8 hVM hSV hsep hprod hVj
local notation "E" => affineOverlapDivisors (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) N

theorem actual_affine_overlap_geometry
    (hVlo : N ^ (2 / 25 : ℝ) ≤ (2 : ℝ) ^ a)
    (hcross : 64 * (2 : ℝ) ^ b * (2 : ℝ) ^ a ≤ (A.primeSlopes (e (.inl 1)) : ℝ) * 2 ^ c) :
    ∀ q ∈ E, ∀ short ∈ (R).moduli, (short : ℝ) * q ≤ (R).M := by
  intro q hq short hshort
  have hqV : (q : ℝ) ≤ (R).V := (affineOverlapDivisors_bound _ (one_lt_of_M26_quarter_le hN).le hq).trans
    ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
      (by norm_num [sieveDelta] : 2 * sieveDelta ≤ (2 / 25 : ℝ))).trans hVlo)
  have hsmax : (short : ℝ) ≤ (R).sMax := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hshort).1).2
  have hsbound := hsmax.trans (R).s_upper
  have hmult := mul_le_mul hsbound hqV (Nat.cast_nonneg q) (by linarith [(R).S_pos] : (0 : ℝ) ≤ 8 * (R).S)
  change 64 * (R).S * (R).V ≤ (R).M at hcross
  exact hmult.trans ((by nlinarith only [mul_nonneg (R).S_pos.le (R).V_nonneg] :
    (8 * (R).S) * (R).V ≤ 64 * (R).S * (R).V).trans hcross)

end

end

end Erdos287.PairPrimeMoment
