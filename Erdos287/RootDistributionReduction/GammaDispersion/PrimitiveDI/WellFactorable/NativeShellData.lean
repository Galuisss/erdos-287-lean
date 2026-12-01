import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedNativeBlock
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.SignedPhysicalFrequency

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset DIMellin
open scoped Classical SchwartzMap FourierTransform

structure SharedShortNativeShellData (N : ℝ) where
  U : ℝ
  v : ℝ
  D : ℝ
  C : ℝ
  T : ℝ
  R : ℝ
  b : ℝ
  S : ℝ
  κ : ℕ
  Q : ℕ
  V : ℕ
  Hcap : ℕ
  Kt : ℕ
  ℓ : ℕ
  scale : ℕ
  leftDiv : ℕ
  rightMul : ℕ
  A : Finset ℕ
  Ns : Finset ℕ
  Hs : Finset ℕ
  K : Finset ℕ
  Js : Finset ℕ
  W : Finset ℤ
  J : ℕ → ℕ → ℕ
  β : ℕ → ℕ → ℕ → ℕ → ℂ
  τ : ℝ
  x : ℝ
  y : ℝ
  a : ℤ
  U_lower : 1 < U
  U_upper : U ≤ N
  v_lower : 1 ≤ v
  v_upper : v ≤ N
  D_lower : 1 ≤ D
  D_upper : D ≤ N
  C_lower : N ^ (1 / 10000 : ℝ) ≤ C
  C_upper : C ≤ N
  T_lower : 1 ≤ T
  T_upper : T ≤ N
  R_lower : 1 ≤ R
  b_lower : 1 ≤ b
  b_upper : b ≤ N ^ ((κ : ℝ) * DITail.omega)
  Q_pos : 0 < Q
  V_pos : 0 < V
  Kt_pos : 0 < Kt
  rightMul_pos : 0 < rightMul
  A_window : A ⊆ Ico Q (2 * Q)
  Ns_window : Ns ⊆ Ico V (2 * V)
  Hs_window : Hs ⊆ Icc 1 Hcap
  V_upper : 2 * (V : ℝ) ≤ N ^ (3 : ℕ)
  Hcap_upper : (Hcap : ℝ) ≤ N ^ (3 : ℕ)
  J_support : ∀ q₁ ∈ A, ∀ q₂ ∈ A, Nat.lcm q₁ q₂ ∣ J q₁ q₂ ∧ 0 < J q₁ q₂
  S_lower : 1 ≤ S
  S_upper : S ≤ N ^ (3 : ℕ)
  QH : (Q : ℝ) ^ 2 ≤ Hcap
  KtS : (Kt : ℝ) ≤ V / S
  HS : (Q : ℝ) ^ 2 * Hcap ≤ S
  QQ : (Q : ℝ) ^ 4 ≤ S
  β_bound : ∀ q₁ ∈ A, ∀ q₂ ∈ A, ∀ t ∈ Icc 1 Kt, ∀ n ∈ Ns, ‖β q₁ q₂ t n‖ ≤ N ^ DITail.omega
  a_ne : a ≠ 0
  K_support : ∀ k ∈ K, 0 < k ∧ (k : ℝ) ≤ N ^ (3 : ℕ)
  Js_support : ∀ j ∈ Js, 0 < j ∧ (j : ℝ) ≤ N ^ (3 : ℕ)
  W_support : ∀ w ∈ W, w ≠ 0 ∧ (w.natAbs : ℝ) ≤ N ^ (3 : ℕ)
  TL : T ≤ U * v
  P₀L : 2 * v * C / D ≤ U * v
  U_model_lower : (Q : ℝ) * (V : ℝ) ^ 2 ≤ b * U
  U_model_upper : U ≤ b * Q * (V : ℝ) ^ 2
  v_model_upper : v ≤ b * Q
  D_model_upper : D ≤ b * R
  C_model_upper : C ≤ b * R * V

namespace SharedShortNativeShellData

variable {N : ℝ}

def B (g : SharedShortNativeShellData N) : ℕ → ℕ → ℤ → ℂ :=
  sharedShortDIMappedPhysicalB g.scale g.leftDiv g.rightMul g.A g.K g.Kt g.ℓ
    (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) g.Ns g.Hs g.J g.β g.τ g.x g.y g.a g.Js g.W

def source (g : SharedShortNativeShellData N) (negativeW : Bool) : ℂ :=
  sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    g.D g.C (typeISecondWindowPNats g.U) (typeISecondWindowPNats g.v) (sharedShortSignedWindow negativeW g.T)
    (typeISecondCompactPNats g.C) (fun u v w ↦ g.B u v w)

def frequency (g : SharedShortNativeShellData N) (negativeW : Bool) (h : ℤ) : ℂ :=
  DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    g.D g.C (typeISecondWindowPNats g.U) (typeISecondWindowPNats g.v) (sharedShortSignedWindow negativeW g.T)
    (typeISecondCompactPNats g.C) (fun u v w ↦ g.B u v w) h

def hIndex (g : SharedShortNativeShellData N) : ℕ := secondHRoundIndex (DITail.height N g.v g.C g.D)

def signedSource (g : SharedShortNativeShellData N) (negativeH negativeW : Bool) (j : ℕ) : ℂ :=
  sharedShortJointSignedBlock g.D g.C (secondHWindowScale j) g.T g.U g.v negativeH negativeW g.B

def mainSize (g : SharedShortNativeShellData N) : ℝ :=
  (g.Q : ℝ) * g.R * (g.V : ℝ) ^ (7 / 2 : ℝ) * g.Hcap * max 1 ((g.R ^ 2 / g.Q) ^ (7 / 64 : ℝ))

end SharedShortNativeShellData
end
end Erdos287.PairPrimeMoment
