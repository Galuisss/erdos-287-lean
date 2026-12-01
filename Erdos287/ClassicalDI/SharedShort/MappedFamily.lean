import Erdos287.ClassicalDI.SharedShort.Energy

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Original joined coefficients, with all compatible records retained. -/
structure MappedFamilyData (x : ℝ) where
  A : Finset ℕ
  Ns : Finset ℕ
  Hs : Finset ℕ
  K : Finset ℕ
  Js : Finset ℕ
  W : Finset ℤ
  Q : ℕ
  V : ℕ
  Y : ℕ
  Kt : ℕ
  ell : ℕ
  scale : ℕ
  leftDiv : ℕ
  rightMul : ℕ
  J : ℕ → ℕ → ℕ
  beta : ℕ → ℕ → ℕ → ℕ → ℂ
  mellin : ℝ
  phaseLeft : ℝ
  phaseRight : ℝ
  frequency : ℤ
  S : ℝ
  Q_pos : 0 < Q
  V_pos : 0 < V
  Kt_pos : 0 < Kt
  rightMul_pos : 0 < rightMul
  A_window : A ⊆ Ico Q (2 * Q)
  Ns_window : Ns ⊆ Ico V (2 * V)
  Hs_window : Hs ⊆ Icc 1 Y
  Ns_cap : ∀ n ∈ Ns, (n : ℝ) ≤ x ^ (3 : ℕ)
  Kt_cap : (Kt : ℝ) ≤ x ^ (3 : ℕ)
  J_support : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂
  S_pos : 0 < S
  QY : (Q : ℝ) ^ 2 ≤ Y
  KtS : (Kt : ℝ) ≤ V / S
  YS : (Q : ℝ) ^ 2 * Y ≤ S
  QQ : (Q : ℝ) ^ 4 ≤ S
  beta_bound : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, ∀ n ∈ Ns,
    ‖beta q₁ q₂ t n‖ ≤ x ^ IntervalMean.v
  frequency_ne : frequency ≠ 0
  K_support : ∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ x ^ (3 : ℕ)
  Js_support : ∀ j ∈ Js, 0 < j ∧ (j : ℝ) ≤ x ^ (3 : ℕ)
  W_support : ∀ w ∈ W, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ x ^ (3 : ℕ)

namespace MappedFamilyData
variable {x : ℝ} (g : MappedFamilyData x)

def B (G : ℝ) : ℕ → ℕ → ℤ → ℂ :=
  sharedShortDIMappedPhysicalB g.scale g.leftDiv g.rightMul g.A g.K g.Kt g.ell G
    g.Ns g.Hs g.J g.beta g.mellin g.phaseLeft g.phaseRight g.frequency g.Js g.W

def massScale : ℝ := (g.V : ℝ) ^ 2 * g.Y ^ 2 / (g.Q : ℝ) ^ 2

theorem massScale_nonneg : 0 ≤ g.massScale := by unfold massScale; positivity

theorem coefficientMass_bound (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (G : ℝ) (hG : 1 ≤ G) (hGsq : G ^ 2 ≤ x ^ IntervalMean.v)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) :
    DITail.coefficientMass Us Vs Ws (fun u v w => g.B G u v w) ≤
      x ^ (10 * IntervalMean.v) * g.massScale := by
  apply (sharedShortDIMappedPhysicalB_coefficientMass_le g.scale g.leftDiv g.rightMul
    g.rightMul_pos g.A g.K g.Kt g.ell G g.Ns g.Hs g.J g.beta g.mellin
    g.phaseLeft g.phaseRight g.frequency g.Js g.W Us Vs Ws).trans
  simpa only [IntervalMean.v, mul_one_div, massScale] using
    joinedColumnEnergy_M0 hx G hG hGsq g.A g.Ns g.Hs g.K g.Q g.V g.Y g.Kt g.ell
    g.Q_pos g.V_pos g.Kt_pos g.A_window g.Ns_window g.Hs_window g.Ns_cap g.Kt_cap
    g.J g.J_support g.S g.S_pos g.QY g.KtS g.YS g.QQ g.beta g.mellin
    g.phaseLeft g.phaseRight g.frequency g.frequency_ne g.beta_bound
    g.K_support g.Js g.W g.Js_support g.W_support

theorem actual_coefficientMass_bound (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) :
    DITail.coefficientMass Us Vs Ws (fun u v w => g.B (overlapCutoff x) u v w) ≤
      x ^ (10 * IntervalMean.v) * g.massScale :=
  g.coefficientMass_bound hx _ (overlapCutoff_one_le hx) (overlapCutoff_sq_le hx) Us Vs Ws

end MappedFamilyData
end
end Erdos287.ClassicalDI.SharedShort
