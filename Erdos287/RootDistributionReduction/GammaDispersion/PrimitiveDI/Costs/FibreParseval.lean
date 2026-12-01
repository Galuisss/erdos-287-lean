import Erdos287.RootDistributionReduction.ShortFourierEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.FibreFourier

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

def baseResidueFibre (B : ℕ) [NeZero B] (I : Finset ℕ) (a : ZMod B) : Finset ℕ :=
  I.filter (fun m : ℕ ↦ (m : ZMod B) = a)

def positiveShortFourier (q : ℕ) [NeZero q] (I : Finset ℕ) (F : ℕ → ℂ) (k : ZMod q) : ℂ :=
  ∑ m ∈ I, F m * ZMod.stdAddChar (k * (m : ZMod q))

theorem positiveShortFourier_parseval_of_injective (q : ℕ) [NeZero q]
    (I : Finset ℕ) (F : ℕ → ℂ) (hinj : Set.InjOn (fun m : ℕ ↦ (m : ZMod q)) I) :
    (∑ k : ZMod q, ‖positiveShortFourier q I F k‖ ^ 2) =
      (q : ℝ) * ∑ m ∈ I, ‖F m‖ ^ 2 := by
  have he (k : ZMod q) : positiveShortFourier q I F k = shortFourierCoefficient I F q (-k) := by
    simp only [positiveShortFourier, shortFourierCoefficient, neg_neg]
  simp_rw [he]
  calc
    _ = ∑ k : ZMod q, ‖shortFourierCoefficient I F q k‖ ^ 2 := by
      apply Fintype.sum_equiv (Equiv.neg (ZMod q))
      intro k
      rfl
    _ = _ := by rw [shortFourierCoefficient_parseval, shortResidueProfile_energy_of_injective I F q hinj]

theorem joint_residue_injective_of_lt_lcm (B q : ℕ) [NeZero B] [NeZero q]
    (I : Finset ℕ) (hI : ∀ m ∈ I, m < Nat.lcm B q) :
    Set.InjOn (fun m : ℕ ↦ ((m : ZMod B), (m : ZMod q))) I := by
  intro m hm n hn he
  have hB := (ZMod.natCast_eq_natCast_iff m n B).mp (congrArg Prod.fst he)
  have hq := (ZMod.natCast_eq_natCast_iff m n q).mp (congrArg Prod.snd he)
  exact (Nat.mod_lcm hB hq).eq_of_lt_of_lt (hI m hm) (hI n hn)

theorem joint_residue_injective_of_lt_product (B q : ℕ) [NeZero B] [NeZero q]
    (hBq : B.Coprime q) (I : Finset ℕ) (hI : ∀ m ∈ I, m < B * q) :
    Set.InjOn (fun m : ℕ ↦ ((m : ZMod B), (m : ZMod q))) I :=
  joint_residue_injective_of_lt_lcm B q I (by simpa only [hBq.lcm_eq_mul] using hI)

theorem fibre_residue_injective (B q : ℕ) [NeZero B] [NeZero q] (I : Finset ℕ)
    (hinj : Set.InjOn (fun m : ℕ ↦ ((m : ZMod B), (m : ZMod q))) I) (a : ZMod B) :
    Set.InjOn (fun m : ℕ ↦ (m : ZMod q)) (baseResidueFibre B I a) := by
  intro m hm n hn he
  exact hinj (mem_filter.mp hm).1 (mem_filter.mp hn).1
    (Prod.ext ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm) he)

theorem baseFibreFourier_parseval (B q : ℕ) [NeZero B] [NeZero q]
    (I : Finset ℕ) (F : ℕ → ℂ)
    (hinj : Set.InjOn (fun m : ℕ ↦ ((m : ZMod B), (m : ZMod q))) I) :
    (∑ a : ZMod B, ∑ k : ZMod q, ‖positiveShortFourier q (baseResidueFibre B I a) F k‖ ^ 2) =
      (q : ℝ) * ∑ m ∈ I, ‖F m‖ ^ 2 := by
  calc
    _ = ∑ a : ZMod B, (q : ℝ) * ∑ m ∈ baseResidueFibre B I a, ‖F m‖ ^ 2 := by
      apply sum_congr rfl
      intro a ha
      exact positiveShortFourier_parseval_of_injective q (baseResidueFibre B I a) F
        (fibre_residue_injective B q I hinj a)
    _ = (q : ℝ) * ∑ a : ZMod B, ∑ m ∈ baseResidueFibre B I a, ‖F m‖ ^ 2 := (mul_sum _ _ _).symm
    _ = _ := congrArg (fun x : ℝ ↦ (q : ℝ) * x)
      (by simpa only [baseResidueFibre] using sum_fiberwise I (fun m : ℕ ↦ (m : ZMod B)) (fun m : ℕ ↦ ‖F m‖ ^ 2))

end

end Erdos287.PairPrimeMoment
