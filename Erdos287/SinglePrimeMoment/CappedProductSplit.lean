import Erdos287.SinglePrimeMoment.MarkedModels

namespace Erdos287.SinglePrimeMoment

noncomputable section

open BFMCoefficients ZeroMomentMellin EulerFactors

def smallPrimeSet (W y : ℕ) : Finset ℕ := Nat.primesLE y \ W.primeFactors

theorem mem_smallPrimeSet {W y p : ℕ} (hW : 0 < W) :
    p ∈ smallPrimeSet W y ↔ p.Prime ∧ p ≤ y ∧ ¬p ∣ W := by
  classical
  simp only [smallPrimeSet, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpy, hp⟩, hn⟩
    exact ⟨hp, hpy, fun hd ↦ hn (Nat.mem_primeFactors.mpr ⟨hp, hd, hW.ne'⟩)⟩
  · rintro ⟨hp, hpy, hn⟩
    exact ⟨⟨hpy, hp⟩, fun h ↦ hn (Nat.dvd_of_mem_primeFactors h)⟩

def smallOutsidePrimes (W y : ℕ) : Finset (OutsidePrime W) := by
  classical
  exact (smallPrimeSet W y).subtype (fun p ↦ p.Prime ∧ ¬p ∣ W)

theorem mem_smallOutsidePrimes {W y : ℕ} (hW : 0 < W) (p : OutsidePrime W) :
    p ∈ smallOutsidePrimes W y ↔ (p : ℕ) ≤ y := by
  classical
  simp only [smallOutsidePrimes, Finset.mem_subtype, mem_smallPrimeSet hW, p.property.1, p.property.2,
    true_and, not_false_eq_true, and_true]

theorem prod_smallOutsidePrimes {W y : ℕ} (hW : 0 < W) (f : ℕ → ℂ) :
    (∏ p ∈ smallOutsidePrimes W y, f p) = ∏ p ∈ smallPrimeSet W y, f p := by
  classical
  exact Finset.prod_subtype_of_mem f (fun p hp ↦
    let h := (mem_smallPrimeSet hW).mp hp; ⟨h.1, h.2.2⟩)

theorem finiteFrozenProduct_smallPrimeSet (W y : ℕ) :
    finiteFrozenProduct (smallPrimeSet W y) = (Mertens.preSievedPrimeProduct y W : ℂ) := by
  unfold finiteFrozenProduct smallPrimeSet Mertens.preSievedPrimeProduct
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  push_cast
  rfl

theorem twoMarkedPrimeFactors_multipliable {k n W : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    Multipliable (fun p : OutsidePrime W ↦ twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) := by
  have hp := totientEuler_hasProd (W := W) hN (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))
  exact (hp.congr_fun fun p ↦ twoMarkedPrimeFactor_eq_localFactor p.property.1 N e s t).multipliable

theorem tprod_finite_modification {ι : Type*} (f g : ι → ℂ) (hf : Multipliable f)
    (S : Finset ι) (hout : ∀ p ∉ S, g p = f p) (hzero : ∀ p ∈ S, f p ≠ 0) :
    (∏' p, g p) = ((∏ p ∈ S, g p) / ∏ p ∈ S, f p) * ∏' p, f p := by
  classical
  let r := fun p ↦ if p ∈ S then g p / f p else 1
  have hr : HasProd r (∏ p ∈ S, r p) := hasProd_prod_of_ne_finset_one (by
    intro p hp
    exact ite_eq_right hp)
  have heq (p : ι) : g p = r p * f p := by
    by_cases hp : p ∈ S
    · dsimp [r]
      rw [ite_eq_left hp, div_mul_cancel₀ _ (hzero p hp)]
    · dsimp [r]
      rw [ite_eq_right hp, one_mul, hout p hp]
  have hprod : (∏ p ∈ S, r p) = (∏ p ∈ S, g p) / ∏ p ∈ S, f p := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ ite_eq_left hp
  have hh := (hr.mul hf.hasProd).congr_fun heq
  rw [hprod] at hh
  exact hh.tprod_eq

theorem cappedEulerProduct_restore {k n W y : ℕ} (hW : 0 < W)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ)
    (hB : (∏ p ∈ smallPrimeSet W y, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) ≠ 0) :
    (∏' p : OutsidePrime W, markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) =
    ((∏ p ∈ smallPrimeSet W y, markedPrimeFactor N (e (.inl 0)) p s t) /
      (∏ p ∈ smallPrimeSet W y, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) *
      ∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t := by
  classical
  have hrestore := tprod_finite_modification
    (fun p : OutsidePrime W ↦ twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)
    (fun p : OutsidePrime W ↦ markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t)
    (twoMarkedPrimeFactors_multipliable e hN s t) (smallOutsidePrimes W y)
    (fun p hp ↦ ite_eq_right (fun hy ↦ hp ((mem_smallOutsidePrimes hW p).mpr hy)))
    (fun p hp ↦ Finset.prod_ne_zero_iff.mp hB p.val ((mem_smallPrimeSet hW).mpr
      ⟨p.property.1, (mem_smallOutsidePrimes hW p).mp hp, p.property.2⟩))
  have hfinite : (∏ p ∈ smallOutsidePrimes W y, markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) =
      ∏ p ∈ smallPrimeSet W y, markedPrimeFactor N (e (.inl 0)) p s t := by
    rw [← prod_smallOutsidePrimes hW]
    apply Finset.prod_congr rfl
    intro p hp
    exact ite_eq_left ((mem_smallOutsidePrimes hW p).mp hp)
  rw [hfinite, prod_smallOutsidePrimes (y := y) hW
    (fun p ↦ twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)] at hrestore
  exact hrestore

end

end Erdos287.SinglePrimeMoment
