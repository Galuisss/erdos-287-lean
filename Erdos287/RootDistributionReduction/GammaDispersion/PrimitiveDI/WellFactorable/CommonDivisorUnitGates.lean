import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.UnitGates

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Classical

theorem sharedWF_common_own_unit_gate_reduce (B U V s d m n : ℕ) (hgap : m ≡ n [MOD s])
    (phase : ℂ) (hphase : phase ≠ 0 → m.Coprime U ∧ n.Coprime V ∧ m.Coprime n) :
    (if (d * m).Coprime (B * U * s) ∧ (d * n).Coprime (B * V * s) then phase else 0) =
      if d.Coprime (B * U * V * s) ∧ m.Coprime B ∧ n.Coprime B then phase else 0 := by
  have hg : ((d * m).Coprime (B * U * s) ∧ (d * n).Coprime (B * V * s)) ↔
      d.Coprime (B * U * V * s) ∧ (m.Coprime (B * U * s) ∧ n.Coprime (B * V * s)) := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    tauto
  calc
    _ = if d.Coprime (B * U * V * s) then
        (if m.Coprime (B * U * s) ∧ n.Coprime (B * V * s) then phase else 0) else 0 := by
      simp only [hg, ite_and]
    _ = if d.Coprime (B * U * V * s) then (if m.Coprime B ∧ n.Coprime B then phase else 0) else 0 := by
      rw [sharedWF_own_unit_gate_reduce B U V s m n hgap phase hphase]
    _ = _ := by simp only [ite_and]

theorem sharedWF_common_full_nonzero_units (Δ q₁ q₂ r₁ r₂ s dL dR m n : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero dL] [NeZero dR] [NeZero r₂] [NeZero m]
    (a b₁ b₂ base t h : ℤ)
    (hp : sharedWFFullExpression Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n a b₁ b₂ base t h ≠ 0) :
    m.Coprime (q₁ * r₁) ∧ n.Coprime (q₂ * r₂) ∧ m.Coprime n := by
  have hh := sharedWF_full_nonzero_units Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n a b₁ b₂ base t h hp
  exact ⟨hh.1.of_dvd_right ⟨dR, by ring⟩, hh.2.1.of_dvd_right ⟨dL, by ring⟩, hh.2.2⟩

theorem sharedWF_common_full_own_unit_gate_reduce (B Δ q₁ q₂ r₁ r₂ s d dL dR m n : ℕ)
    [NeZero Δ] [NeZero q₁] [NeZero q₂] [NeZero dL] [NeZero dR] [NeZero r₂] [NeZero m]
    (hgap : m ≡ n [MOD s]) (a b₁ b₂ base t h : ℤ) :
    (if (d * m).Coprime (B * (q₁ * r₁) * s) ∧ (d * n).Coprime (B * (q₂ * r₂) * s) then
      sharedWFFullExpression Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n a b₁ b₂ base t h else 0) =
      if d.Coprime (B * (q₁ * r₁) * (q₂ * r₂) * s) ∧ m.Coprime B ∧ n.Coprime B then
        sharedWFFullExpression Δ (q₁ * dR) (q₂ * dL) r₁ r₂ s m n a b₁ b₂ base t h else 0 := by
  exact sharedWF_common_own_unit_gate_reduce B (q₁ * r₁) (q₂ * r₂) s d m n hgap _
    (sharedWF_common_full_nonzero_units Δ q₁ q₂ r₁ r₂ s dL dR m n a b₁ b₂ base t h)

end

end Erdos287.PairPrimeMoment
