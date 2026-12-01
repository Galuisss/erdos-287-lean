import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelLevels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobius

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShort_gcd_four_product_le (a r b s : ℕ) (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) (hs : 0 < s) :
    Nat.gcd (a * r) (b * s) ≤ Nat.gcd a b * Nat.gcd a s * Nat.gcd r b * Nat.gcd r s := by
  calc
    _ ≤ Nat.gcd (a * r) b * Nat.gcd (a * r) s := sharedShort_gcd_product_le _ b s hb hs
    _ = Nat.gcd b (a * r) * Nat.gcd s (a * r) := by rw [Nat.gcd_comm (a * r) b, Nat.gcd_comm (a * r) s]
    _ ≤ (Nat.gcd b a * Nat.gcd b r) * (Nat.gcd s a * Nat.gcd s r) :=
      Nat.mul_le_mul (sharedShort_gcd_product_le b a r ha hr) (sharedShort_gcd_product_le s a r ha hr)
    _ = _ := by
      rw [Nat.gcd_comm b a, Nat.gcd_comm b r, Nat.gcd_comm s a, Nat.gcd_comm s r]
      ring

theorem sharedShort_gcd_halves_mul_le (g a b : ℕ) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd g a * Nat.gcd g b ≤ g * Nat.gcd a b := by
  have hG : Nat.gcd (Nat.gcd g a) (Nat.gcd g b) ∣ Nat.gcd a b := Nat.dvd_gcd
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right g a))
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right g b))
  have hL : Nat.lcm (Nat.gcd g a) (Nat.gcd g b) ∣ g :=
    Nat.lcm_dvd (Nat.gcd_dvd_left g a) (Nat.gcd_dvd_left g b)
  have hprod := Nat.mul_dvd_mul hG hL
  rw [Nat.gcd_mul_lcm] at hprod
  have he := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) hg) hprod
  simpa only [mul_comm] using he

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelOverlap_four_bound (l z : ActualDensityLabel A e N Aux WF 1) {G : ℝ}
    (hG : 0 ≤ G)
    (haa : (Nat.gcd l.val.1 z.val.1 : ℝ) ≤ G) (har : (Nat.gcd l.val.1 z.val.2 : ℝ) ≤ G)
    (hra : (Nat.gcd l.val.2 z.val.1 : ℝ) ≤ G) (hrr : (Nat.gcd l.val.2 z.val.2 : ℝ) ≤ G) :
    (actualSharedLabelOverlap l z : ℝ) ≤ G ^ (4 : ℕ) := by
  have hl₁ := Nat.pos_of_ne_zero (actualDensityLabel_good l).1.ne_zero
  have hz₁ := Nat.pos_of_ne_zero (actualDensityLabel_good z).1.ne_zero
  have hl₂ := Nat.pos_of_mul_pos_right (actualDensityLabel_good l).2.2.2.1
  have hz₂ := Nat.pos_of_mul_pos_right (actualDensityLabel_good z).2.2.2.1
  have he : (actualSharedLabelOverlap l z : ℝ) ≤
      (Nat.gcd l.val.1 z.val.1 : ℝ) * (Nat.gcd l.val.1 z.val.2 : ℝ) *
        (Nat.gcd l.val.2 z.val.1 : ℝ) * (Nat.gcd l.val.2 z.val.2 : ℝ) := by
    exact_mod_cast sharedShort_gcd_four_product_le l.val.1 l.val.2 z.val.1 z.val.2 hl₁ hl₂ hz₁ hz₂
  apply he.trans
  calc
    _ ≤ G * G * G * G := by gcongr
    _ = _ := by ring

end
end Erdos287.PairPrimeMoment
