import Erdos287.ZeroMomentMellin.Decorations
import Erdos287.ZeroMomentMellin.LocalFactors

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem prime_dvd_lcm_iff {p d e : ℕ} (hp : p.Prime) : p ∣ Nat.lcm d e ↔ p ∣ d ∨ p ∣ e :=
  ⟨fun h ↦ hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul _ _)),
    fun h ↦ h.elim (fun h ↦ h.trans (Nat.dvd_lcm_left _ _)) (fun h ↦ h.trans (Nat.dvd_lcm_right _ _))⟩

theorem assemble_modulus_product {k W : ℕ} (a : PrimeDecoration k W) :
    (∏ i, Nat.lcm ((assemble a).1 i) ((assemble a).2 i)) = ∏ p ∈ a.support, (p : ℕ) := by
  let P := ∏ p ∈ a.support, (p : ℕ)
  let q : Fin k → ℕ := fun i ↦ Nat.lcm ((assemble a).1 i) ((assemble a).2 i)
  have hqdiv (i : Fin k) : q i ∣ P := by
    apply Nat.lcm_dvd
    · exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    · exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hPsq : Squarefree P := product_primes_squarefree a.support
  have hqsq : Squarefree (∏ i, q i) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      exact Nat.coprime_iff_isRelPrime.mp (assemble_coprimeModuli a
        (fun h ↦ hij (Fin.succ_inj.mp h)))
    · intro i _
      exact hPsq.squarefree_of_dvd (hqdiv i)
  apply squarefree_eq_of_prime_divisors hqsq hPsq
  intro p hp
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact hi.trans (hqdiv i)
  · intro h
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hpEq : p = (r : ℕ) := ((r.property.1.dvd_iff_eq hp.ne_one).mp hpr).symm
    have hnr : a r ≠ PrimeState.absent := Finsupp.mem_support_iff.mp hr
    rw [hpEq]
    cases hs : a r with
    | absent => exact (hnr hs).elim
    | left i =>
      exact ((prime_dvd_assemble_left a r i).mpr (Or.inl hs)).trans
        ((Nat.dvd_lcm_left _ _).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ i)))
    | right i =>
      exact ((prime_dvd_assemble_right a r i).mpr (Or.inl hs)).trans
        ((Nat.dvd_lcm_right _ _).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ i)))
    | both i =>
      exact ((prime_dvd_assemble_left a r i).mpr (Or.inr hs)).trans
        ((Nat.dvd_lcm_left _ _).trans (Finset.dvd_prod_of_mem q (Finset.mem_univ i)))

theorem mellinExponential_add (t u s : ℝ) :
    mellinExponential (t + u) s = mellinExponential t s * mellinExponential u s := by
  unfold mellinExponential
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem moebius_prime_product {W : ℕ} (S : Finset (OutsidePrime W)) :
    ArithmeticFunction.moebius (∏ p ∈ S, (p : ℕ)) = ∏ p ∈ S, ArithmeticFunction.moebius (p : ℕ) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp ih =>
    have hcop : (p : ℕ).Coprime (∏ q ∈ S, (q : ℕ)) :=
      (p.property.1.coprime_iff_not_dvd).mpr (fun h ↦ hp ((prime_dvd_product_iff p S).mp h))
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.gcd_eq_one, ih]

theorem mellinExponential_log_product {W : ℕ} (S : Finset (OutsidePrime W)) (N s : ℝ) :
    mellinExponential (Real.log ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) / Real.log N) s =
      ∏ p ∈ S, mellinExponential (Real.log (p : ℕ) / Real.log N) s := by
  induction S using Finset.induction with
  | empty => simp [mellinExponential]
  | @insert p S hp ih =>
    have hprod : (∏ q ∈ S, (q : ℕ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ ↦ q.property.1.ne_zero)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr p.property.1.ne_zero) (Nat.cast_ne_zero.mpr hprod),
      add_div, mellinExponential_add, ih]

def oneDivisorFactor (N : ℝ) (d : ℕ) (s : ℝ) : ℂ :=
  (ArithmeticFunction.moebius d : ℂ) * mellinExponential (Real.log d / Real.log N) s

theorem oneDivisorFactor_prime_product {W : ℕ} (S : Finset (OutsidePrime W)) (N s : ℝ) :
    oneDivisorFactor N (∏ p ∈ S, (p : ℕ)) s = ∏ p ∈ S, oneDivisorFactor N p s := by
  unfold oneDivisorFactor
  rw [moebius_prime_product, mellinExponential_log_product, Finset.prod_mul_distrib]
  push_cast
  rfl

def stateNumerator {k : ℕ} (N : ℝ) (p : ℕ) : PrimeState k → (Fin k → ℝ) → (Fin k → ℝ) → ℂ
  | .absent, _, _ => 1
  | .left i, s, _ => oneDivisorFactor N p (s i)
  | .right i, _, s' => oneDivisorFactor N p (s' i)
  | .both i, s, s' => oneDivisorFactor N p (s i) * oneDivisorFactor N p (s' i)

def stateWeight {k : ℕ} (N : ℝ) (p : ℕ) (v : PrimeState k) (s s' : Fin k → ℝ) : ℂ :=
  match v with
  | .absent => 1
  | _ => stateNumerator N p v s s' / (p : ℂ)

theorem divisorMellinFactor_assemble_product {k W : ℕ} (a : PrimeDecoration k W) (N : ℝ)
    (s s' : Fin k → ℝ) :
    divisorMellinFactor N (assemble a).1 s * divisorMellinFactor N (assemble a).2 s' =
      ∏ p ∈ a.support, stateNumerator N p (a p) s s' := by
  have hd : divisorMellinFactor N (assemble a).1 s = ∏ p ∈ a.support,
      ∏ i, if a p = PrimeState.left i ∨ a p = PrimeState.both i then oneDivisorFactor N p (s i) else 1 := by
    change (∏ i, oneDivisorFactor N (∏ p ∈ leftPrimes a i, (p : ℕ)) (s i)) = _
    simp_rw [oneDivisorFactor_prime_product, leftPrimes, Finset.prod_filter]
    exact Finset.prod_comm
  have he : divisorMellinFactor N (assemble a).2 s' = ∏ p ∈ a.support,
      ∏ i, if a p = PrimeState.right i ∨ a p = PrimeState.both i then oneDivisorFactor N p (s' i) else 1 := by
    change (∏ i, oneDivisorFactor N (∏ p ∈ rightPrimes a i, (p : ℕ)) (s' i)) = _
    simp_rw [oneDivisorFactor_prime_product, rightPrimes, Finset.prod_filter]
    exact Finset.prod_comm
  rw [hd, he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  cases hs : a p <;> simp [stateNumerator, Finset.prod_ite_eq, eq_comm]

theorem crtDirichletTerm_assemble_product {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    (a : PrimeDecoration k (preSieveModulus U A.modulus)) (s s' : Fin k → ℝ) :
    crtDirichletTerm A U N (assemble a) s s' = (preSieveModulus U A.modulus : ℂ)⁻¹ *
      ∏ p ∈ a.support, stateWeight N p (a p) s s' := by
  rw [crtDirichletTerm_assemble]
  congr 1
  have hstate : ∀ p ∈ a.support, stateWeight N p (a p) s s' = stateNumerator N p (a p) s s' / (p : ℂ) := by
    intro p hp
    have hn : a p ≠ PrimeState.absent := Finsupp.mem_support_iff.mp hp
    cases hs : a p <;> simp_all [stateWeight]
  rw [Finset.prod_congr rfl hstate, Finset.prod_div_distrib]
  change (∏ i, oneDivisorFactor N ((assemble a).1 i) (s i) *
      oneDivisorFactor N ((assemble a).2 i) (s' i) / (Nat.lcm ((assemble a).1 i) ((assemble a).2 i) : ℂ)) = _
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  change divisorMellinFactor N (assemble a).1 s * divisorMellinFactor N (assemble a).2 s' /
      (∏ i, (Nat.lcm ((assemble a).1 i) ((assemble a).2 i) : ℂ)) = _
  rw [divisorMellinFactor_assemble_product]
  congr 1
  rw [← Nat.cast_prod, assemble_modulus_product, Nat.cast_prod]

theorem stateWeight_coordinate_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (s s' : Fin k → ℝ) (i : Fin k) :
    stateWeight N p (PrimeState.left i) s s' + stateWeight N p (PrimeState.right i) s s' +
      stateWeight N p (PrimeState.both i) s s' = coordinatePrimeContribution N p (s i) (s' i) := by
  simp [stateWeight, stateNumerator, oneDivisorFactor, coordinatePrimeContribution, coordinateDirichletTerm,
    ArithmeticFunction.moebius_apply_prime hp, mellinExponential]

def primeStateEquiv (k : ℕ) : PrimeState k ≃ Option (Fin k ⊕ Fin k ⊕ Fin k) where
  toFun
    | .absent => none
    | .left i => some (.inl i)
    | .right i => some (.inr (.inl i))
    | .both i => some (.inr (.inr i))
  invFun
    | none => .absent
    | some (.inl i) => .left i
    | some (.inr (.inl i)) => .right i
    | some (.inr (.inr i)) => .both i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | (i | (i | i)) <;> rfl

theorem stateWeight_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ) (s s' : Fin k → ℝ) :
    (∑ v : PrimeState k, stateWeight N p v s s') = primeDirichletFactor k N p s s' := by
  rw [← (primeStateEquiv k).symm.sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, primeStateEquiv, Equiv.symm_mk, Equiv.coe_fn_mk,
    stateWeight, stateNumerator, primeDirichletFactor]
  simp_rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [stateWeight, stateNumerator, add_assoc] using stateWeight_coordinate_sum hp N s s' i

end

end Erdos287.ZeroMomentMellin
