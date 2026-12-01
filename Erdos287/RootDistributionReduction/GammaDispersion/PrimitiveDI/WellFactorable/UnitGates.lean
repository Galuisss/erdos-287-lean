import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

theorem sharedShort_coprime_of_gap (s m n : ℕ) (hgap : m ≡ n [MOD s]) (hmn : m.Coprime n) :
    m.Coprime s ∧ n.Coprime s := by
  have hm : m.Coprime s := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hd : Nat.gcd m s ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.gcd_dvd_left m s)
      ((hgap.dvd_iff (Nat.gcd_dvd_right m s)).mp (Nat.gcd_dvd_left m s))
    rw [hmn.gcd_eq_one] at hd
    exact Nat.dvd_one.mp hd
  refine ⟨hm, ?_⟩
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rw [← hgap.gcd_eq]
  exact hm.gcd_eq_one

theorem sharedWF_reciprocal_nonzero_units (Δ U V m n : ℕ) [NeZero (V * m)] (d : ℤ)
    (hphase : Kloosterman.reciprocalPhase (V * m) d (((Δ * U * n : ℕ) : ZMod (V * m))) ≠ 0) :
    m.Coprime U ∧ n.Coprime V ∧ m.Coprime n := by
  have hu : IsUnit (((Δ * U * n : ℕ) : ZMod (V * m))) := by
    by_contra hnu
    exact hphase (by simp only [Kloosterman.reciprocalPhase, ite_eq_right hnu])
  have hc := (ZMod.isUnit_iff_coprime _ _).mp hu
  refine ⟨?_, ?_, ?_⟩
  · exact ((hc.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left U Δ) n)).of_dvd_right (dvd_mul_left m V)).symm
  · exact (hc.of_dvd_left (dvd_mul_left n (Δ * U))).of_dvd_right (dvd_mul_right V m)
  · exact ((hc.of_dvd_left (dvd_mul_left n (Δ * U))).of_dvd_right (dvd_mul_left m V)).symm

theorem sharedWF_full_nonzero_units (Δ q₁ q₂ r₁ r₂ s m n : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero r₂] [NeZero m]
    (a b₁ b₂ m₀ t h : ℤ)
    (hphase : sharedWFFullExpression Δ q₁ q₂ r₁ r₂ s m n a b₁ b₂ m₀ t h ≠ 0) :
    m.Coprime (q₁ * r₁) ∧ n.Coprime (q₂ * r₂) ∧ m.Coprime n := by
  apply sharedWF_reciprocal_nonzero_units Δ (q₁ * r₁) (q₂ * r₂) m n (h * a * t)
  intro hz
  apply hphase
  simp only [sharedWFFullExpression, hz, mul_zero, zero_mul]

theorem sharedWF_own_unit_gate_reduce (B U V s m n : ℕ) (hgap : m ≡ n [MOD s])
    (phase : ℂ) (hphase : phase ≠ 0 → m.Coprime U ∧ n.Coprime V ∧ m.Coprime n) :
    (if m.Coprime (B * U * s) ∧ n.Coprime (B * V * s) then phase else 0) =
    if m.Coprime B ∧ n.Coprime B then phase else 0 := by
  by_cases hb : m.Coprime B ∧ n.Coprime B
  · by_cases hz : phase = 0
    · simp only [hz, ite_self]
    · have hu := hphase hz
      have hs := sharedShort_coprime_of_gap s m n hgap hu.2.2
      have ho := And.intro ((hb.1.mul_right hu.1).mul_right hs.1)
        ((hb.2.mul_right hu.2.1).mul_right hs.2)
      simp only [ite_eq_left hb, ite_eq_left ho]
  · have ho : ¬(m.Coprime (B * U * s) ∧ n.Coprime (B * V * s)) := by
      intro h
      exact hb ⟨h.1.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right B U) s),
        h.2.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right B V) s)⟩
    simp only [ite_eq_right hb, ite_eq_right ho]

end

end Erdos287.PairPrimeMoment
