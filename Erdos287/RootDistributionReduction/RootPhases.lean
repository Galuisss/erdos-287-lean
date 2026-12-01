import Erdos287.RootDistributionReduction.LabelAbel
import Erdos287.DIPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem product_modEq_coprime_left {u v q a : ℕ} (ha : a.Coprime q) (h : u * v ≡ a [MOD q]) :
    u.Coprime q := by
  have heq : ((u * v : ℕ) : ZMod q) = (a : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hunit := (ZMod.isUnit_iff_coprime a q).mpr ha
  rw [← heq, Nat.cast_mul] at hunit
  exact (ZMod.isUnit_iff_coprime u q).mp (isUnit_of_mul_isUnit_left hunit)

theorem product_modEq_iff_inverse {u v q a : ℕ} (hu : u.Coprime q) :
    u * v ≡ a [MOD q] ↔ (v : ZMod q) = (a : ZMod q) * (u : ZMod q)⁻¹ := by
  have hunit := (ZMod.isUnit_iff_coprime u q).mpr hu
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  constructor
  · intro h
    calc
      _ = (v : ZMod q) * ((u : ZMod q) * (u : ZMod q)⁻¹) := by rw [ZMod.mul_inv_of_unit _ hunit, mul_one]
      _ = ((u : ZMod q) * v) * (u : ZMod q)⁻¹ := by ring
      _ = _ := by rw [h]
  · intro h
    rw [h]
    calc
      _ = (a : ZMod q) * ((u : ZMod q) * (u : ZMod q)⁻¹) := by ring
      _ = _ := by rw [ZMod.mul_inv_of_unit _ hunit, mul_one]

theorem hbCongruenceBilinear_eq_unit_rows (s : Finset ℕ) (b j : ℕ) (selection : HBSelection)
    (q a : ℕ) (ha : a.Coprime q) :
    hbCongruenceBilinear s b j selection q a =
      ∑ u ∈ Finset.Icc 1 (s.sup id), if u.Coprime q then
        ∑ v ∈ Finset.Icc 1 (s.sup id), if (v : ZMod q) = (a : ZMod q) * (u : ZMod q)⁻¹ then
          hbGroupedCoefficient s b j selection u v else 0
      else 0 := by
  classical
  unfold hbCongruenceBilinear
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hcop : u.Coprime q
  · rw [ite_eq_left hcop]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [product_modEq_iff_inverse hcop]
  · rw [ite_eq_right hcop]
    apply Finset.sum_eq_zero
    intro v hv
    exact ite_eq_right (fun h ↦ hcop (product_modEq_coprime_left ha h))

/-- The inverse-unit phase of the actual product congruence is exactly the
reciprocal phase used by the DI Poisson modules. -/
theorem root_pullback_phase_reciprocal {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (a : ZMod q) (h : ℤ) :
    Poisson.labelPhase q (Poisson.pullbackLabels u {a}) (fun _ ↦ (1 : ℂ)) h =
      Kloosterman.reciprocalPhase q (h * (a.val : ℤ)) (u : ZMod q) := by
  classical
  have he := Poisson.labelPhase_pullback u {a} (fun _ ↦ (1 : ℂ)) h
  simp only [Finset.sum_singleton, one_mul, DIPoisson.fourier_residue] at he
  rw [he]
  simp only [Kloosterman.reciprocalPhase, u.isUnit, ite_true, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
  congr 1
  ring

def hbReciprocalPhaseBlock (s : Finset ℕ) (b j : ℕ) (selection : HBSelection)
    (q : ℕ) [NeZero q] (n : ℤ) (v : ℕ) : ℂ :=
  ∑ u ∈ Finset.Icc 1 (s.sup id), hbGroupedCoefficient s b j selection u v *
    Kloosterman.reciprocalPhase q n (u : ZMod q)

/-- Complete finite Fourier expansion of the actual HB reciprocal row. -/
theorem hbReciprocalPhaseBlock_completion (s : Finset ℕ) (b j : ℕ) (selection : HBSelection)
    (q : ℕ) [NeZero q] (n : ℤ) (v : ℕ) :
    hbReciprocalPhaseBlock s b j selection q n v = (q : ℂ)⁻¹ *
      ∑ h : ZMod q, (∑ u ∈ Finset.Icc 1 (s.sup id), hbGroupedCoefficient s b j selection u v *
        ZMod.stdAddChar (h * (u : ZMod q))) * Kloosterman.sum q (-h) (n : ZMod q) := by
  classical
  have hk (h : ZMod q) : Kloosterman.completeKloosterman q (-h) n = Kloosterman.sum q (-h) (n : ZMod q) := by
    simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (Kloosterman.sum_intCast q (-(h.val : ℤ)) n).symm
  unfold hbReciprocalPhaseBlock
  simp_rw [Kloosterman.reciprocalPhase_fourier, hk]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  ring

end

end Erdos287.PairPrimeMoment
