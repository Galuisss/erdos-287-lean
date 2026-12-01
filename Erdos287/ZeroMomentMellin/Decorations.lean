import Erdos287.ZeroMomentMellin.PrimeSupport

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

local instance (p : Prop) : Decidable p := Classical.propDecidable p

inductive PrimeState (k : ℕ)
  | absent
  | left (i : Fin k)
  | right (i : Fin k)
  | both (i : Fin k)
  deriving DecidableEq, Fintype

instance (k : ℕ) : Zero (PrimeState k) := ⟨PrimeState.absent⟩

abbrev OutsidePrime (W : ℕ) := {p : ℕ // p.Prime ∧ ¬p ∣ W}

abbrev PrimeDecoration (k W : ℕ) := OutsidePrime W →₀ PrimeState k

def leftPrimes {k W : ℕ} (a : PrimeDecoration k W) (i : Fin k) : Finset (OutsidePrime W) :=
  a.support.filter fun p ↦ a p = PrimeState.left i ∨ a p = PrimeState.both i

def rightPrimes {k W : ℕ} (a : PrimeDecoration k W) (i : Fin k) : Finset (OutsidePrime W) :=
  a.support.filter fun p ↦ a p = PrimeState.right i ∨ a p = PrimeState.both i

def assemble {k W : ℕ} (a : PrimeDecoration k W) : (Fin k → ℕ) × (Fin k → ℕ) :=
  (fun i ↦ ∏ p ∈ leftPrimes a i, (p : ℕ), fun i ↦ ∏ p ∈ rightPrimes a i, (p : ℕ))

theorem prime_dvd_product_iff {W : ℕ} (p : OutsidePrime W) (S : Finset (OutsidePrime W)) :
    (p : ℕ) ∣ ∏ q ∈ S, (q : ℕ) ↔ p ∈ S := by
  constructor
  · intro h
    have hp : Nat.Prime (p : ℕ) := p.property.1
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hpq' : p = q := Subtype.ext ((q.property.1.dvd_iff_eq p.property.1.ne_one).mp hpq).symm
    exact hpq'.symm ▸ hq
  · intro hp
    exact Finset.dvd_prod_of_mem _ hp

theorem product_primes_squarefree {W : ℕ} (S : Finset (OutsidePrime W)) :
    Squarefree (∏ p ∈ S, (p : ℕ)) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact (Nat.coprime_primes p.property.1 q.property.1).mpr (fun h ↦ hpq (Subtype.ext h))
  · intro p _
    exact p.property.1.squarefree

theorem assemble_squarefree {k W : ℕ} (a : PrimeDecoration k W) :
    (∀ i, Squarefree ((assemble a).1 i)) ∧ (∀ i, Squarefree ((assemble a).2 i)) :=
  ⟨fun _ ↦ product_primes_squarefree _, fun _ ↦ product_primes_squarefree _⟩

theorem prime_dvd_assemble_left {k W : ℕ} (a : PrimeDecoration k W) (p : OutsidePrime W) (i : Fin k) :
    (p : ℕ) ∣ (assemble a).1 i ↔ a p = PrimeState.left i ∨ a p = PrimeState.both i := by
  rw [assemble, prime_dvd_product_iff]
  simp only [leftPrimes, Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> rw [h] <;>
      change _ ≠ PrimeState.absent <;> intro hz <;> cases hz

theorem prime_dvd_assemble_right {k W : ℕ} (a : PrimeDecoration k W) (p : OutsidePrime W) (i : Fin k) :
    (p : ℕ) ∣ (assemble a).2 i ↔ a p = PrimeState.right i ∨ a p = PrimeState.both i := by
  rw [assemble, prime_dvd_product_iff]
  simp only [rightPrimes, Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> rw [h] <;>
      change _ ≠ PrimeState.absent <;> intro hz <;> cases hz

theorem assemble_injective {k W : ℕ} : Function.Injective (assemble (k := k) (W := W)) := by
  intro a b hab
  apply Finsupp.ext
  intro p
  have hleft : ∀ i, (a p = PrimeState.left i ∨ a p = PrimeState.both i) ↔
      (b p = PrimeState.left i ∨ b p = PrimeState.both i) := by
    intro i
    rw [← prime_dvd_assemble_left, ← prime_dvd_assemble_left, hab]
  have hright : ∀ i, (a p = PrimeState.right i ∨ a p = PrimeState.both i) ↔
      (b p = PrimeState.right i ∨ b p = PrimeState.both i) := by
    intro i
    rw [← prime_dvd_assemble_right, ← prime_dvd_assemble_right, hab]
  cases ha : a p <;> cases hb : b p <;> simp_all

def decodeState {k W : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ)) (p : OutsidePrime W) : PrimeState k :=
  if hp : (p : ℕ) ∈ tuplePrimeSupport x then
    let i := Classical.choose ((mem_tuplePrimeSupport x p).mp hp)
    if (p : ℕ) ∣ x.1 i then
      if (p : ℕ) ∣ x.2 i then PrimeState.both i else PrimeState.left i
    else PrimeState.right i
  else PrimeState.absent

def decode {k : ℕ} (W : ℕ) (x : (Fin k → ℕ) × (Fin k → ℕ)) : PrimeDecoration k W :=
  Finsupp.onFinset ((tuplePrimeSupport x).subtype (fun p ↦ p.Prime ∧ ¬p ∣ W)) (decodeState x)
    (fun p hne ↦ by
      rw [Finset.mem_subtype]
      by_contra hp
      exact hne (by simp [decodeState, hp]; rfl))

@[simp] theorem decode_apply {k W : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ)) (p : OutsidePrime W) :
    decode W x p = decodeState x p := rfl

theorem decode_prime_bits {k W : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ))
    (hpos : (∀ i, x.1 i ≠ 0) ∧ (∀ i, x.2 i ≠ 0))
    (hpc : MaynardSieve.CoprimeModuli W (fun i ↦ Nat.lcm (x.1 i) (x.2 i)))
    (p : OutsidePrime W) (i : Fin k) :
    ((decode W x p = PrimeState.left i ∨ decode W x p = PrimeState.both i) ↔ (p : ℕ) ∣ x.1 i) ∧
    ((decode W x p = PrimeState.right i ∨ decode W x p = PrimeState.both i) ↔ (p : ℕ) ∣ x.2 i) := by
  by_cases hp : (p : ℕ) ∈ tuplePrimeSupport x
  · let j := Classical.choose ((mem_tuplePrimeSupport x p).mp hp)
    have hj := Classical.choose_spec ((mem_tuplePrimeSupport x p).mp hp)
    change p.val ∈ (x.1 j).primeFactors ∨ p.val ∈ (x.2 j).primeFactors at hj
    have hpj : (p : ℕ) ∣ Nat.lcm (x.1 j) (x.2 j) := hj.elim
      (fun h ↦ (Nat.dvd_of_mem_primeFactors h).trans (Nat.dvd_lcm_left _ _))
      (fun h ↦ (Nat.dvd_of_mem_primeFactors h).trans (Nat.dvd_lcm_right _ _))
    obtain ⟨u, hu, huniq⟩ := (unique_coordinate_of_coprimeModuli hpc hp).2.2
    have hji : ∀ l, (p : ℕ) ∣ Nat.lcm (x.1 l) (x.2 l) → j = l := fun l hl ↦
      (huniq j hpj).trans (huniq l hl).symm
    have hD : (p : ℕ) ∣ x.1 i ↔ j = i ∧ (p : ℕ) ∣ x.1 j := by
      constructor
      · intro h
        have heq := hji i (h.trans (Nat.dvd_lcm_left _ _))
        exact ⟨heq, heq ▸ h⟩
      · rintro ⟨rfl, h⟩
        exact h
    have hE : (p : ℕ) ∣ x.2 i ↔ j = i ∧ (p : ℕ) ∣ x.2 j := by
      constructor
      · intro h
        have heq := hji i (h.trans (Nat.dvd_lcm_right _ _))
        exact ⟨heq, heq ▸ h⟩
      · rintro ⟨rfl, h⟩
        exact h
    have hdec : decode W x p = if (p : ℕ) ∣ x.1 j then
        (if (p : ℕ) ∣ x.2 j then PrimeState.both j else PrimeState.left j) else PrimeState.right j := by
      simp only [decode_apply, decodeState, dite_eq_left hp]
      rfl
    rw [hdec, hD, hE]
    have hnonempty : (p : ℕ) ∣ x.1 j ∨ (p : ℕ) ∣ x.2 j := hj.elim
      (fun h ↦ Or.inl (Nat.dvd_of_mem_primeFactors h)) (fun h ↦ Or.inr (Nat.dvd_of_mem_primeFactors h))
    rcases hnonempty with hd | he
    · by_cases he : (p : ℕ) ∣ x.2 j <;> simp [hd, he]
    · by_cases hd : (p : ℕ) ∣ x.1 j <;> simp [hd, he]
  · have hd : ¬(p : ℕ) ∣ x.1 i := fun h ↦ hp ((mem_tuplePrimeSupport x p).mpr
      ⟨i, Or.inl (Nat.mem_primeFactors.mpr ⟨p.property.1, h, hpos.1 i⟩)⟩)
    have he : ¬(p : ℕ) ∣ x.2 i := fun h ↦ hp ((mem_tuplePrimeSupport x p).mpr
      ⟨i, Or.inr (Nat.mem_primeFactors.mpr ⟨p.property.1, h, hpos.2 i⟩)⟩)
    simp [decodeState, hp, hd, he]

theorem product_primes_coprime {W : ℕ} (S : Finset (OutsidePrime W)) :
    (∏ p ∈ S, (p : ℕ)).Coprime W :=
  Nat.Coprime.prod_left fun p _ ↦ (p.property.1.coprime_iff_not_dvd).mpr p.property.2

theorem squarefree_eq_of_prime_divisors {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (h : ∀ p : ℕ, p.Prime → (p ∣ a ↔ p ∣ b)) : a = b := by
  calc
    a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha).symm
    _ = ∏ p ∈ b.primeFactors, p := by
      congr 1
      ext p
      rw [Nat.mem_primeFactors_of_ne_zero ha.ne_zero, Nat.mem_primeFactors_of_ne_zero hb.ne_zero]
      exact and_congr_right (h p)
    _ = b := Nat.prod_primeFactors_of_squarefree hb

theorem assemble_decode {k W : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ))
    (hsq : (∀ i, Squarefree (x.1 i)) ∧ (∀ i, Squarefree (x.2 i)))
    (hpc : MaynardSieve.CoprimeModuli W (fun i ↦ Nat.lcm (x.1 i) (x.2 i))) :
    assemble (decode W x) = x := by
  have hpos : (∀ i, x.1 i ≠ 0) ∧ (∀ i, x.2 i ≠ 0) :=
    ⟨fun i ↦ (hsq.1 i).ne_zero, fun i ↦ (hsq.2 i).ne_zero⟩
  have hW (i : Fin k) : W.Coprime (Nat.lcm (x.1 i) (x.2 i)) := by
    have hi0 : (0 : Fin (k + 1)) ≠ i.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_succ] at hv
      omega
    exact hpc hi0
  apply Prod.ext
  · funext i
    apply squarefree_eq_of_prime_divisors ((assemble_squarefree (decode W x)).1 i) (hsq.1 i)
    intro p hp
    by_cases hpW : p ∣ W
    · have hleft : ¬p ∣ (assemble (decode W x)).1 i := by
        intro h
        have hc := product_primes_coprime (leftPrimes (decode W x) i)
        exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hpW)
      have hright : ¬p ∣ x.1 i := by
        intro h
        exact hp.not_dvd_one ((hW i).gcd_eq_one ▸ Nat.dvd_gcd hpW (h.trans (Nat.dvd_lcm_left _ _)))
      simp [hleft, hright]
    · let q : OutsidePrime W := ⟨p, hp, hpW⟩
      exact (prime_dvd_assemble_left (decode W x) q i).trans (decode_prime_bits x hpos hpc q i).1
  · funext i
    apply squarefree_eq_of_prime_divisors ((assemble_squarefree (decode W x)).2 i) (hsq.2 i)
    intro p hp
    by_cases hpW : p ∣ W
    · have hleft : ¬p ∣ (assemble (decode W x)).2 i := by
        intro h
        have hc := product_primes_coprime (rightPrimes (decode W x) i)
        exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hpW)
      have hright : ¬p ∣ x.2 i := by
        intro h
        exact hp.not_dvd_one ((hW i).gcd_eq_one ▸ Nat.dvd_gcd hpW (h.trans (Nat.dvd_lcm_right _ _)))
      simp [hleft, hright]
    · let q : OutsidePrime W := ⟨p, hp, hpW⟩
      exact (prime_dvd_assemble_right (decode W x) q i).trans (decode_prime_bits x hpos hpc q i).2

theorem crtDirichletTerm_tsum_decorations {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    (s s' : Fin k → ℝ) :
    (∑' x : (Fin k → ℕ) × (Fin k → ℕ), crtDirichletTerm A U N x s s') =
      ∑' a : PrimeDecoration k (preSieveModulus U A.modulus),
        crtDirichletTerm A U N (assemble a) s s' := by
  symm
  apply (assemble_injective (k := k) (W := preSieveModulus U A.modulus)).tsum_eq
    (f := fun x ↦ crtDirichletTerm A U N x s s')
  intro x hx
  exact ⟨decode (preSieveModulus U A.modulus) x,
    assemble_decode x (crtDirichletTerm_nonzero_squarefree A U N hx)
      (crtDirichletTerm_nonzero_coprime A U N hx)⟩

theorem crtDirichletTerm_decorations_norm_summable {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    {N : ℝ} (hN : 1 < N) (s s' : Fin k → ℝ) :
    Summable (fun a : PrimeDecoration k (preSieveModulus U A.modulus) ↦
      ‖crtDirichletTerm A U N (assemble a) s s'‖) :=
  (crtDirichletTerm_norm_summable A U hN s s').comp_injective assemble_injective

theorem assemble_coprimeModuli {k W : ℕ} (a : PrimeDecoration k W) :
    MaynardSieve.CoprimeModuli W (fun i ↦ Nat.lcm ((assemble a).1 i) ((assemble a).2 i)) := by
  let q : Fin k → ℕ := fun i ↦ Nat.lcm ((assemble a).1 i) ((assemble a).2 i)
  have hW (i : Fin k) : W.Coprime (q i) := by
    apply Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _)
    exact (product_primes_coprime (leftPrimes a i)).symm.mul_right
      (product_primes_coprime (rightPrimes a i)).symm
  have hq : Pairwise (fun i j ↦ (q i).Coprime (q j)) := by
    intro i j hij
    apply Nat.coprime_of_dvd'
    intro p hp hpi hpj
    have hpW : ¬p ∣ W := fun h ↦ hp.not_dvd_one ((hW i).gcd_eq_one ▸ Nat.dvd_gcd h hpi)
    let r : OutsidePrime W := ⟨p, hp, hpW⟩
    have hi : p ∣ (assemble a).1 i ∨ p ∣ (assemble a).2 i :=
      hp.dvd_mul.mp (hpi.trans (Nat.lcm_dvd_mul _ _))
    have hj : p ∣ (assemble a).1 j ∨ p ∣ (assemble a).2 j :=
      hp.dvd_mul.mp (hpj.trans (Nat.lcm_dvd_mul _ _))
    change (r : ℕ) ∣ (assemble a).1 i ∨ (r : ℕ) ∣ (assemble a).2 i at hi
    change (r : ℕ) ∣ (assemble a).1 j ∨ (r : ℕ) ∣ (assemble a).2 j at hj
    rw [prime_dvd_assemble_left, prime_dvd_assemble_right] at hi hj
    cases hs : a r <;> simp_all
  intro i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · intro h
      exact (h rfl).elim
    · intro _
      exact hW j
  · intro j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · intro _
      exact (hW i).symm
    · intro hij
      exact hq (fun h ↦ hij (congrArg Fin.succ h))

theorem assemble_slopes_coprime {k : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (a : PrimeDecoration k (preSieveModulus U A.modulus)) (i : Fin k) :
    (A.primeSlopes i).Coprime (Nat.lcm ((assemble a).1 i) ((assemble a).2 i)) := by
  apply Nat.coprime_of_dvd'
  intro p hp hps hpq
  have hpW := dvd_preSieveModulus_of_dvd A.modulus_pos.ne' hp (hps.trans (A.primeSlopes_dvd_modulus i)) (U := U)
  have hi0 : (0 : Fin (k + 1)) ≠ i.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_succ] at hv
    omega
  have hc := assemble_coprimeModuli a hi0
  exact hc.gcd_eq_one ▸ Nat.dvd_gcd hpW hpq

theorem crtDirichletTerm_assemble {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    (a : PrimeDecoration k (preSieveModulus U A.modulus)) (s s' : Fin k → ℝ) :
    crtDirichletTerm A U N (assemble a) s s' = (preSieveModulus U A.modulus : ℂ)⁻¹ *
      ∏ i, coordinateDirichletTerm N ((assemble a).1 i) ((assemble a).2 i) (s i) (s' i) := by
  rw [crtDirichletTerm_eq, ite_eq_left ⟨assemble_coprimeModuli a, assemble_slopes_coprime A U a⟩]

end

end Erdos287.ZeroMomentMellin
