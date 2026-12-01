import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Analysis.Complex.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem complex_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ x ∈ s, f x : ℝ) : ℂ) = ∑ x ∈ s, (f x : ℂ) :=
  map_sum Complex.ofRealHom f s

def productPairDomain (s : Finset ℕ) : Finset (ℕ × ℕ) := s.biUnion Nat.divisorsAntidiagonal

theorem convolution_weighted_sum_eq_pairs (f g : ArithmeticFunction ℝ) (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ m ∈ s, ((f * g) m : ℂ) * w m) =
      ∑ p ∈ productPairDomain s, (f p.1 : ℂ) * (g p.2 : ℂ) * w (p.1 * p.2) := by
  classical
  have hdis : (s : Set ℕ).Pairwise (fun m n ↦ Disjoint m.divisorsAntidiagonal n.divisorsAntidiagonal) := by
    intro m hm n hn hmn
    apply Finset.disjoint_left.mpr
    intro p hpm hpn
    exact hmn ((Nat.mem_divisorsAntidiagonal.mp hpm).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hpn).1)
  rw [productPairDomain, Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro m hm
  rw [ArithmeticFunction.mul_apply, complex_finset_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]

theorem productPairDomain_eq_rectangle {s : Finset ℕ} {B : ℕ}
    (hpos : ∀ m ∈ s, 0 < m) (hB : ∀ m ∈ s, m ≤ B) :
    productPairDomain s = (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter (fun p ↦ p.1 * p.2 ∈ s) := by
  classical
  ext p
  simp only [productPairDomain, Finset.mem_biUnion, Nat.mem_divisorsAntidiagonal,
    Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨m, hm, heq, hm0⟩
    have hmpos := hpos m hm
    have hp1 : p.1 ∣ m := ⟨p.2, heq.symm⟩
    have hp2 : p.2 ∣ m := ⟨p.1, by rw [mul_comm]; exact heq.symm⟩
    exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hp1 hmpos, (Nat.le_of_dvd hmpos hp1).trans (hB m hm)⟩,
      ⟨Nat.pos_of_dvd_of_pos hp2 hmpos, (Nat.le_of_dvd hmpos hp2).trans (hB m hm)⟩⟩, heq ▸ hm⟩
  · rintro ⟨hpair, hm⟩
    exact ⟨p.1 * p.2, hm, rfl, (hpos _ hm).ne'⟩

theorem productPairDomain_coord_bounds {s : Finset ℕ} {B : ℕ} (hB : ∀ m ∈ s, m ≤ B)
    {p : ℕ × ℕ} (hp : p ∈ productPairDomain s) : p.1 ≤ B ∧ p.2 ≤ B := by
  obtain ⟨m, hm, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hprod, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hmpos := Nat.pos_of_ne_zero hm0
  exact ⟨(Nat.le_of_dvd hmpos ⟨p.2, hprod.symm⟩).trans (hB m hm),
    (Nat.le_of_dvd hmpos ⟨p.1, by rw [mul_comm]; exact hprod.symm⟩).trans (hB m hm)⟩

theorem mem_productPairDomain {s : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ productPairDomain s ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ∈ s := by
  classical
  constructor
  · intro hp
    obtain ⟨m, hm, hp⟩ := Finset.mem_biUnion.mp hp
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    exact ⟨Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp),
      Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp), hprod ▸ hm⟩
  · rintro ⟨hu, hv, hm⟩
    exact Finset.mem_biUnion.mpr ⟨_, hm, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hu hv).ne'⟩⟩

theorem complex_convolution_weighted_sum_eq_pairs (f g : ArithmeticFunction ℂ) (Q : Finset ℕ) (E : ℕ → ℂ) :
    (∑ q ∈ Q, (f * g) q * E q) =
      ∑ p ∈ productPairDomain Q, f p.1 * g p.2 * E (p.1 * p.2) := by
  have hdis : (Q : Set ℕ).Pairwise (fun m n ↦ Disjoint m.divisorsAntidiagonal n.divisorsAntidiagonal) := by
    intro m hm n hn hmn
    apply Finset.disjoint_left.mpr
    intro p hpm hpn
    exact hmn ((Nat.mem_divisorsAntidiagonal.mp hpm).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hpn).1)
  rw [productPairDomain, Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro m hm
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]

end

end Erdos287.PairPrimeMoment
