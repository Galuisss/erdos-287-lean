import Erdos287.ClassicalDI.Parameters
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational length and moment inequalities for the 145-group classical DI route. -/
namespace Erdos287.ClassicalDI

noncomputable section

structure Block (θ ξ : ℝ) : Prop where
  theta_lo : 0 ≤ θ
  theta_hi : θ ≤ 2 * δ
  xi_lo : 1/2 - θ - τ ≤ ξ
  xi_hi : ξ ≤ b

theorem groupable {θ ξ : ℝ} (h : Block θ ξ) : 7/24 < σ θ ξ ∧ σ θ ξ < 4/13 := by
  rcases h with ⟨_, hθ, hx, hx'⟩
  constructor <;> dsimp [σ, δ, τ, b] at * <;> linarith

/-- The first Poisson frequency is shorter than the level, and the
geometric small-argument Bessel test is valid in Type I. -/
theorem completionI {θ ξ ρ s m : ℝ} (h : Block θ ξ) (hm : m ≤ θ+ξ)
    (hs : ρ+s=ξ) (hlo : ξ-(σ θ ξ-3*θ-τ) ≤ ρ)
    (hhi : ρ ≤ b-(σ θ ξ-3*θ-τ)) :
    (2*ρ+s+m-1)-(θ+2*ρ) < -1/10 ∧ s-θ/2 > 24/100 := by
  rcases h with ⟨hθ, hθ', hx, hx'⟩
  dsimp [σ, δ, τ, b] at *
  constructor <;> linarith

/-- The diagonal is unsquared. The four remaining errors are fourth powers.
The last inequalities supply the coefficient norm and the first Poisson split. -/
theorem typeI {θ ξ ρ s m : ℝ} (h : Block θ ξ) (hm : σ θ ξ ≤ m)
    (hs : ρ + s = ξ) (hlo : ξ - (σ θ ξ - 3*θ - τ) ≤ ρ)
    (hhi : ρ ≤ b - (σ θ ξ - 3*θ - τ)) :
    (3*θ+s-m)/2 ≤ -τ/2 ∧
    4*θ+4*ρ+2*s-2 ≤ -46/100 ∧
    5*θ+4*ρ+s-1-m ≤ -51/1000 ∧
    4*θ+3*ρ+2*s-1-m ≤ -136/1000000 ∧
    5*θ+2*ρ+s-3*m ≤ -128/1000 ∧
    θ < ρ ∧ 2*θ+s-m ≤ -τ ∧ 1+θ-ξ-2*m < -8/100 := by
  rcases h with ⟨hθ, hθ', hx, hx'⟩
  dsimp [σ, δ, τ, b] at *
  repeat' constructor
  all_goals linarith

/-- The first three errors use the natural cutoff (unsquared), the next
three the enlarged cutoff (squared). The last six are support conditions. -/
theorem typeII {θ ξ ρ s ν κ : ℝ} (h : Block θ ξ)
    (hn : 1 - 3 * σ θ ξ ≤ ν) (hn' : ν ≤ 1/4)
    (hs : ρ + s = ξ) (hk : κ = ν - s)
    (hlo : ξ - (ν - τ) ≤ ρ) (hhi : ρ ≤ b - (ν - τ)) :
    3*θ+ρ-s/2+ν-1/2 ≤ -80/1000000 ∧
    5*θ/2+ρ/2+5*ν/4-1/2 ≤ -43/1000 ∧
    17*θ/8+3*ρ/4+ν-1/2 ≤ -336/10000 ∧
    6*θ+2*κ-ν ≤ -48/1000 ∧
    5*θ+κ+ν/2-ρ ≤ -124/1000 ∧
    17*θ/4+κ-ρ/2 ≤ -105/1000 ∧
    4*θ-s < -76/1000 ∧ 4*θ+2*ρ+ν-1 < -165/1000000 ∧
    ρ+3*(θ+ν)/2 < 1-τ ∧ ρ+s < 1-τ ∧ s > 1/26 ∧ ν > 1/15 ∧ ρ-θ/2 > 1/5 := by
  rcases h with ⟨hθ, hθ', hx, hx'⟩
  dsimp [σ, δ, τ, b] at *
  repeat' constructor
  all_goals linarith

/-- Compute the exponents from the second Cauchy prefactor, its reference
mass and the two DI monomials. Here H is the signed length exponent. -/
theorem typeIIPowers (θ ρ s ν κ H : ℝ) :
    let pref := 2*θ+κ+(1-ν)+1-2*ρ-2*s
    let refMass := 1-ν+2*ν-s
    let coeff := -θ+ν+H
    let diag := κ+2*θ+2*ρ+2*ν+H
    let di₁ := (4*θ+2*ρ+5*ν)/2
    let di₂ := (5*θ/2+3*ρ+4*ν)/2
    pref+diag-2*refMass = 4*θ+2*κ+H-ν ∧
    pref+coeff+di₁-2*refMass = 3*θ+κ+ν/2+H-ρ ∧
    pref+coeff+di₂-2*refMass = 9*θ/4+κ+H-ρ/2 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem sieve_and_window :
    let u : ℝ := momentError
    let η : ℝ := momentEta
    let ratio := 145*(1+u)/(200000*(1-u)*(1-η)) +
      (2/bs+3/10000+u)*(1+u)*(1+η)/((1-u)^2*(1-η)^2)
    bs+4*δ^2 < b ∧ 2 < 4*(bs-1/10000000) ∧ 4*(bs-1/10000000) < 3 ∧
    (9/10)*δ*400000000000*(69/100) > 200000 ∧
    ratio < 37163/10000 ∧ (37163/10000 : ℝ) < 145/39 ∧
    (38997/1000 : ℝ)/(1060001/10000) > 40320/109601 + 1/100000 := by
  norm_num [bs, b, δ, momentError, momentEta]

/-- Among any forty distinct centres in [0,144] two have a good distance. -/
theorem independent_centres (A : Finset ℤ)
    (hb : ∀ x ∈ A, 0 ≤ x ∧ x ≤ 144)
    (he : ∀ x ∈ A, ∀ y ∈ A, ¬ (39 ≤ y-x ∧ y-x ≤ 106)) : A.card ≤ 39 := by
  classical
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    have ha : a ∈ A := A.min'_mem hA
    let f := fun x : ℤ => if x-a ≤ 38 then x-a else x-a-145
    let B := A.image f
    have hf : Set.InjOn f A := by
      intro x hx y hy hxy
      obtain ⟨_, hx'⟩ := hb x hx
      obtain ⟨hy', _⟩ := hb y hy
      have hx0 := (hb x hx).1
      have hy1 := (hb y hy).2
      dsimp [f] at hxy
      split at hxy <;> split at hxy <;> omega
    have hB : B.Nonempty := hA.image f
    have span (u : ℤ) (hu : u ∈ B) (v : ℤ) (hv : v ∈ B) : v ≤ u+38 := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
      have hax : a ≤ x := A.min'_le x hx
      have hay : a ≤ y := A.min'_le y hy
      have ha0 := (hb a ha).1
      have hx1 := (hb x hx).2
      have hy1 := (hb y hy).2
      have ex := he a ha x hx
      have ey := he a ha y hy
      have exy := he x hx y hy
      have eyx := he y hy x hx
      dsimp [f]
      split <;> split <;> omega
    let m := B.min' hB
    have hsub : B ⊆ Finset.Icc m (m+38) :=
      fun v hv => Finset.mem_Icc.mpr ⟨B.min'_le v hv, span m (B.min'_mem hB) v hv⟩
    calc
      A.card = B.card := (Finset.card_image_of_injOn hf).symm
      _ ≤ (Finset.Icc m (m+38)).card := Finset.card_le_card hsub
      _ = 39 := by rw [Int.card_Icc]; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

end
end Erdos287.ClassicalDI
