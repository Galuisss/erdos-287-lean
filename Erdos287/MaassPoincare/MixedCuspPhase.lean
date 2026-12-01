module

public import Erdos287.CuspNormalizer.MixedRows
public import Erdos287.MaassPoincare.KloostermanPhase

/-! The exact complete Kloosterman phase of the genuine mixed-cusp rows. -/

@[expose] public section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer

/-- The actual reduced mixed row associated with a unit modulo `v*c`. -/
def mixedRowOfUnit (u v c : ℕ) [NeZero (v * c)]
    (hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)) (d : (ZMod (v * c))ˣ) : MixedRow u v :=
  ⟨((c : ℤ), (((d : ZMod (v * c)).val : ℕ) : ℤ)), by
    have hd : IsCoprime ((((d : ZMod (v * c)).val : ℕ) : ℤ)) ((v * c : ℕ) : ℤ) := by
      apply (ZMod.coe_int_isUnit_iff_isCoprime _ (v * c)).mp _ |>.symm
      simp
    simpa only [Nat.cast_mul] using hcop.mul_left hd⟩

lemma mixedRowOfUnit_top_inverse (u v c : ℕ) [NeZero (v * c)]
    (hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)) (d : (ZMod (v * c))ˣ) :
    ((mixedRowOfUnit u v c hcop d).datum.a : ZMod (v * c)) =
      (↑(ZMod.unitOfIsCoprime (u : ℤ) hcop)⁻¹ : ZMod (v * c)) * (↑d⁻¹ : ZMod (v * c)) := by
  let r := (mixedRowOfUnit u v c hcop d).datum
  let e := ZMod.unitOfIsCoprime (u : ℤ) hcop
  have hu : (↑e⁻¹ : ZMod (v * c)) * (u : ZMod (v * c)) = 1 := by
    have he : (e : ZMod (v * c)) = (u : ZMod (v * c)) := by simp [e]
    simpa only [Units.inv_eq_val_inv, he] using e.inv_val
  have hd : (d : ZMod (v * c)) * (↑d⁻¹ : ZMod (v * c)) = 1 := d.val_inv
  have hdet : (u : ZMod (v * c)) * (r.a : ZMod (v * c)) * (d : ZMod (v * c)) = 1 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod (v * c))) r.bezout
    have hvc : (v : ZMod (v * c)) * (c : ZMod (v * c)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    have hc : r.c = (c : ℤ) := rfl
    have hrd : (r.d : ZMod (v * c)) = (d : ZMod (v * c)) := by
      change ((((d : ZMod (v * c)).val : ℕ) : ℤ) : ZMod (v * c)) = _
      simp
    push_cast at hh
    rw [hc, hrd] at hh
    push_cast at hh
    have hz : (v : ZMod (v * c)) * (r.b : ZMod (v * c)) * (c : ZMod (v * c)) = 0 := by
      calc
        _ = ((v : ZMod (v * c)) * (c : ZMod (v * c))) * (r.b : ZMod (v * c)) := by ring
        _ = 0 := by rw [hvc, zero_mul]
    simpa only [hz, sub_zero] using hh
  change (r.a : ZMod (v * c)) = _
  calc
    _ = ((↑e⁻¹ : ZMod (v * c)) * (u : ZMod (v * c))) *
        ((r.a : ZMod (v * c)) * ((d : ZMod (v * c)) * (↑d⁻¹ : ZMod (v * c)))) := by
      rw [hu, hd, one_mul, mul_one]
    _ = (↑e⁻¹ : ZMod (v * c)) * ((u : ZMod (v * c)) * (r.a : ZMod (v * c)) * (d : ZMod (v * c))) *
        (↑d⁻¹ : ZMod (v * c)) := by ring
    _ = _ := by rw [hdet, mul_one]

lemma mixedRowOfUnit_phase (u v c : ℕ) [NeZero (v * c)]
    (hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)) (n m : ℤ) (d : (ZMod (v * c))ˣ) :
    phase n (((mixedRowOfUnit u v c hcop d).datum.a : ℝ) / (v * c : ℕ)) *
      phase m (((d : ZMod (v * c)).val : ℝ) / (v * c : ℕ)) =
      ZMod.stdAddChar ((m : ZMod (v * c)) * (d : ZMod (v * c)) +
        ((n : ZMod (v * c)) * (↑(ZMod.unitOfIsCoprime (u : ℤ) hcop)⁻¹ : ZMod (v * c))) *
          (↑d⁻¹ : ZMod (v * c))) := by
  have he := phase_fraction_mul_eq_stdAddChar (v * c) n m
    (mixedRowOfUnit u v c hcop d).datum.a (((d : ZMod (v * c)).val : ℕ) : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, mixedRowOfUnit_top_inverse] at he
  rw [he]
  congr 1
  ring

/-- Complete reduced mixed-cusp rows give exactly the full Kloosterman sum, with the inverse-`u`
parameter dictated by the genuine normalized cusp matrix. -/
theorem sum_mixedRowOfUnit_phase (u v c : ℕ) [NeZero (v * c)]
    (hcop : IsCoprime (u : ℤ) ((v * c : ℕ) : ℤ)) (n m : ℤ) :
    (∑ d : (ZMod (v * c))ˣ,
      phase n (((mixedRowOfUnit u v c hcop d).datum.a : ℝ) / (v * c : ℕ)) *
        phase m (((d : ZMod (v * c)).val : ℝ) / (v * c : ℕ))) =
      kloostermanSum (v * c) m
        (n * ((((ZMod.unitOfIsCoprime (u : ℤ) hcop)⁻¹ : (ZMod (v * c))ˣ) : ZMod (v * c)).val : ℕ)) := by
  unfold kloostermanSum
  apply Finset.sum_congr rfl
  intro d hd
  rw [mixedRowOfUnit_phase]
  push_cast
  rw [ZMod.natCast_zmod_val]

end
end Erdos287.MaassPoincare
