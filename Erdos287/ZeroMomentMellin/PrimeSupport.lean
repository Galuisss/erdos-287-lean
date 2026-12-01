import Erdos287.ZeroMomentMellin.AbsoluteConvergence

namespace Erdos287.ZeroMomentMellin

noncomputable section

open MeasureTheory Set Filter BFMCoefficients

theorem crtDirichletTerm_nonzero_squarefree {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    {x : (Fin k → ℕ) × (Fin k → ℕ)} {s s' : Fin k → ℝ}
    (hx : crtDirichletTerm A U N x s s' ≠ 0) :
    (∀ i, Squarefree (x.1 i)) ∧ (∀ i, Squarefree (x.2 i)) := by
  have hprod := mul_ne_zero_iff.mp hx
  have hd : divisorMellinFactor N x.1 s ≠ 0 := (mul_ne_zero_iff.mp hprod.1).2
  have he : divisorMellinFactor N x.2 s' ≠ 0 := hprod.2
  constructor
  · intro i
    have hfactor := (Finset.prod_ne_zero_iff.mp hd) i (Finset.mem_univ i)
    have hmu : ArithmeticFunction.moebius (x.1 i) ≠ 0 := by
      intro h
      exact (mul_ne_zero_iff.mp hfactor).1 (by simp [h])
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
  · intro i
    have hfactor := (Finset.prod_ne_zero_iff.mp he) i (Finset.mem_univ i)
    have hmu : ArithmeticFunction.moebius (x.2 i) ≠ 0 := by
      intro h
      exact (mul_ne_zero_iff.mp hfactor).1 (by simp [h])
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu

theorem crtDirichletTerm_nonzero_coprime {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    {x : (Fin k → ℕ) × (Fin k → ℕ)} {s s' : Fin k → ℝ}
    (hx : crtDirichletTerm A U N x s s' ≠ 0) :
    MaynardSieve.CoprimeModuli (preSieveModulus U A.modulus) (fun i ↦ Nat.lcm (x.1 i) (x.2 i)) := by
  classical
  rw [crtDirichletTerm_eq] at hx
  split_ifs at hx with hc
  · exact hc.1
  · exact (hx rfl).elim

def tuplePrimeSupport {k : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ)) : Finset ℕ :=
  Finset.univ.biUnion fun i ↦ (x.1 i).primeFactors ∪ (x.2 i).primeFactors

theorem mem_tuplePrimeSupport {k : ℕ} (x : (Fin k → ℕ) × (Fin k → ℕ)) (p : ℕ) :
    p ∈ tuplePrimeSupport x ↔ ∃ i, p ∈ (x.1 i).primeFactors ∨ p ∈ (x.2 i).primeFactors := by
  classical
  simp [tuplePrimeSupport]

theorem unique_coordinate_of_coprimeModuli {k W : ℕ}
    {x : (Fin k → ℕ) × (Fin k → ℕ)}
    (hpc : MaynardSieve.CoprimeModuli W (fun i ↦ Nat.lcm (x.1 i) (x.2 i)))
    {p : ℕ} (hp : p ∈ tuplePrimeSupport x) :
    p.Prime ∧ ¬p ∣ W ∧
      ∃! i, p ∣ Nat.lcm (x.1 i) (x.2 i) := by
  obtain ⟨i, hi⟩ := (mem_tuplePrimeSupport x p).mp hp
  have hp' : p.Prime := hi.elim (fun h ↦ (Nat.mem_primeFactors.mp h).1)
    (fun h ↦ (Nat.mem_primeFactors.mp h).1)
  have hpi : p ∣ Nat.lcm (x.1 i) (x.2 i) := hi.elim
    (fun h ↦ (Nat.dvd_of_mem_primeFactors h).trans (Nat.dvd_lcm_left _ _))
    (fun h ↦ (Nat.dvd_of_mem_primeFactors h).trans (Nat.dvd_lcm_right _ _))
  have hW : ¬p ∣ W := by
    intro hpW
    have hi0 : (0 : Fin (k + 1)) ≠ i.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_succ] at hv
      omega
    have hc := hpc hi0
    change W.Coprime (Nat.lcm (x.1 i) (x.2 i)) at hc
    exact hp'.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpW hpi)
  refine ⟨hp', hW, i, hpi, ?_⟩
  intro j hpj
  by_contra hji
  have hs : i.succ ≠ j.succ := fun h ↦ hji (Fin.succ_inj.mp h).symm
  have hc := hpc hs
  change (Nat.lcm (x.1 i) (x.2 i)).Coprime (Nat.lcm (x.1 j) (x.2 j)) at hc
  exact hp'.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpi hpj)

theorem unique_coordinate_of_prime_support {k : ℕ} (A : IntegerTemplate k) (U : ℕ) (N : ℝ)
    {x : (Fin k → ℕ) × (Fin k → ℕ)} {s s' : Fin k → ℝ}
    (hx : crtDirichletTerm A U N x s s' ≠ 0) {p : ℕ} (hp : p ∈ tuplePrimeSupport x) :
    p.Prime ∧ ¬p ∣ preSieveModulus U A.modulus ∧
      ∃! i, p ∣ Nat.lcm (x.1 i) (x.2 i) :=
  unique_coordinate_of_coprimeModuli (crtDirichletTerm_nonzero_coprime A U N hx) hp

end

end Erdos287.ZeroMomentMellin
