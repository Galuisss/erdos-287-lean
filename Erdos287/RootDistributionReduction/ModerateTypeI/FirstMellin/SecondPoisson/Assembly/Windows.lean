module

public import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Arithmetic
public import Mathlib.Data.PNat.Basic

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def typeISecondInitialPNats (L : ℕ) : Finset ℕ+ := (Icc 1 L).subtype (0 < ·)

theorem typeISecondInitialPNats_mem (L : ℕ) (v : ℕ+) :
    v ∈ typeISecondInitialPNats L ↔ (v : ℕ) ≤ L := by
  change v ∈ (Icc 1 L).subtype (0 < ·) ↔ (v : ℕ) ≤ L
  exact mem_subtype.trans (mem_Icc.trans (and_iff_right v.pos))

theorem typeISecond_sum_positive_subtype {A : Type*} [AddCommMonoid A]
    (T : Finset ℕ) (hT : ∀ v ∈ T, 0 < v) (G : ℕ+ → A) :
    (∑ v ∈ T.subtype (0 < ·), G v) =
      ∑ v ∈ T, if hv : 0 < v then G ⟨v, hv⟩ else 0 := by
  classical
  let F (v : ℕ) := if hv : 0 < v then G ⟨v, hv⟩ else 0
  calc
    _ = ∑ v ∈ T.subtype (0 < ·), F v := by
      apply sum_congr rfl
      intro v hv
      simp only [F, dif_pos v.property]
    _ = _ := sum_subtype_of_mem F hT

theorem typeISecondInitialPNats_rounded_sum {A : Type*} [AddCommMonoid A]
    (J : ℕ) (G : ℕ+ → A) :
    (∑ v ∈ typeISecondInitialPNats (secondHWindowEnd J), G v) =
      ∑ j ∈ range (J + 1), ∑ v ∈ (secondHWindow j).subtype (0 < ·), G v := by
  classical
  let F (v : ℕ) := if hv : 0 < v then G ⟨v, hv⟩ else 0
  calc
    _ = ∑ v ∈ Icc 1 (secondHWindowEnd J), F v :=
      typeISecond_sum_positive_subtype _ (fun v hv ↦ (mem_Icc.mp hv).1) G
    _ = ∑ j ∈ range (J + 1), ∑ v ∈ secondHWindow j, F v := secondHWindow_sum J F
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      exact (typeISecond_sum_positive_subtype _ (fun v hv ↦ (secondHWindow_mem j v).mp hv |>.1) G).symm

end
end Erdos287.PairPrimeMoment
