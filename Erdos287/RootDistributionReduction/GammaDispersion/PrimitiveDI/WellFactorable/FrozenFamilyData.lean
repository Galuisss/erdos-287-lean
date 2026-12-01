import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NativeShellBound
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedShellModel
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.UniformSupportCaps
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenFamilyRounded

namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical SchwartzMap FourierTransform

structure SharedShortFrozenFamilyData (N : ℝ) where
  F : ℕ
  cl : SharedShortLabelClass
  dL : ℕ
  dR : ℕ
  ℓ : ℕ
  Q : ℕ
  V : ℕ
  Y : ℕ
  Kt : ℕ
  S : ℕ
  R : ℝ
  Qs : Finset ℕ
  Ns : Finset ℕ
  Hs : Finset ℕ
  β : ℕ → ℕ → ℕ → ℕ → ℂ
  τ : ℝ
  x : ℝ
  y : ℝ
  a : ℤ
  F_pos : 0 < F
  overlap_pos : 0 < cl.overlap
  aux_left_pos : 0 < cl.auxLeft
  aux_right_pos : 0 < cl.auxRight
  main_left_pos : 0 < cl.mainLeft
  main_right_pos : 0 < cl.mainRight
  aux_left_dvd : cl.auxLeft ∣ cl.overlap
  aux_right_dvd : cl.auxRight ∣ cl.overlap
  main_left_le : cl.mainLeft ≤ cl.overlap
  main_right_le : cl.mainRight ≤ cl.overlap
  dL_pos : 0 < dL
  dR_pos : 0 < dR
  ell_pos : 0 < ℓ
  Q_pos : 0 < Q
  Kt_pos : 0 < Kt
  S_pos : 0 < S
  F_small : (F : ℝ) ≤ N ^ DITail.omega
  overlap_small : (cl.overlap : ℝ) ≤ N ^ DITail.omega
  dilation_small : ((dL * dR : ℕ) : ℝ) ≤ N ^ DITail.omega
  Q_upper : (Q : ℝ) ≤ N ^ (1 / 1000 : ℝ)
  V_lower : N ^ (1 / 25 : ℝ) ≤ (V : ℝ)
  V_upper : (V : ℝ) ≤ N ^ (1 / 3 : ℝ)
  R_lower : N ^ (1 / 5 : ℝ) ≤ R
  R_upper : R ≤ N ^ (27 / 50 : ℝ)
  Y_upper : (Y : ℝ) ≤ N ^ (3 : ℕ)
  S_upper : (S : ℝ) ≤ N ^ (3 : ℕ)
  QY : (Q : ℝ) ^ 2 ≤ Y
  KtS : (Kt : ℝ) ≤ V / S
  strong : 1000 * (Q : ℝ) ^ 2 * Y ≤ S
  Qs_window : Qs ⊆ Ico Q (2 * Q)
  Ns_window : Ns ⊆ Ico V (2 * V)
  Hs_window : Hs ⊆ Icc 1 Y
  β_bound : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ t ∈ Icc 1 Kt, ∀ n ∈ Ns, ‖β q₁ q₂ t n‖ ≤ N ^ DITail.omega
  a_ne : a ≠ 0
  a_abs : (a.natAbs : ℝ) ≤ F

namespace SharedShortFrozenFamilyData
variable {N : ℝ}

def scale (g : SharedShortFrozenFamilyData N) : ℕ := ((g.F * g.cl.overlap) / g.cl.auxLeft) * g.dR
def bNat (g : SharedShortFrozenFamilyData N) : ℕ := 32 * g.F * g.cl.overlap * g.dL * g.dR
def b (g : SharedShortFrozenFamilyData N) : ℝ := g.bNat
def D (g : SharedShortFrozenFamilyData N) : ℝ := g.R / (2 * g.cl.mainLeft)
def C (g : SharedShortFrozenFamilyData N) (doubleC : Bool) : ℝ :=
  (if doubleC then 2 else 1) * (g.R / (2 * g.cl.mainRight)) * g.V
 def J (g : SharedShortFrozenFamilyData N) : ℕ → ℕ → ℕ :=
  sharedShortMappedClassPeriod (g.F * g.cl.overlap) g.cl.auxLeft g.cl.auxRight g.dL g.dR
 def K (g : SharedShortFrozenFamilyData N) : Finset ℕ := sharedShortUniformProductLevels g.V
 def Js (g : SharedShortFrozenFamilyData N) : Finset ℕ := sharedShortUniformJoinedLevels g.Q g.V
 def W (g : SharedShortFrozenFamilyData N) : Finset ℤ := sharedShortUniformFrequencies g.a g.Kt g.V g.Y
 def beta (g : SharedShortFrozenFamilyData N) : ℕ → ℕ → ℕ → ℕ → ℂ :=
  sharedShortAuxClassCoefficient g.cl (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) g.β
 def B (g : SharedShortFrozenFamilyData N) : ℕ → ℕ → ℤ → ℂ :=
  sharedShortDIMappedPhysicalB g.scale g.dL g.cl.auxRight g.Qs g.K g.Kt g.ℓ
    (Real.exp ((Real.log N) ^ (1 / 16 : ℝ))) g.Ns g.Hs g.J g.beta g.τ g.x g.y g.a g.Js (g.W.erase 0)
 def family (g : SharedShortFrozenFamilyData N) (doubleC : Bool) : ℂ :=
  sharedShortFrozenSmoothedFamily g.D (g.C doubleC) (g.F * g.cl.overlap) g.cl (Real.exp ((Real.log N) ^ (1 / 16 : ℝ)))
    g.Qs g.K g.Kt g.ℓ g.Ns g.Hs g.W g.dL g.dR g.β g.τ g.x g.y g.a
 def zero (g : SharedShortFrozenFamilyData N) (doubleC : Bool) : ℂ :=
  sharedShortFrozenSmoothedFamily g.D (g.C doubleC) (g.F * g.cl.overlap) g.cl (Real.exp ((Real.log N) ^ (1 / 16 : ℝ)))
    g.Qs g.K g.Kt g.ℓ g.Ns g.Hs {0} g.dL g.dR g.β g.τ g.x g.y g.a
 def shell (g : SharedShortFrozenFamilyData N) (doubleC negativeW : Bool) (U v T : ℝ) : ℂ :=
  sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    g.D (g.C doubleC) (typeISecondWindowPNats U) (typeISecondWindowPNats v) (sharedShortSignedWindow negativeW T)
    (typeISecondCompactPNats (g.C doubleC)) (fun u v w ↦ g.B u v w)
 def mainSize (g : SharedShortFrozenFamilyData N) : ℝ :=
  (g.Q : ℝ) * g.R * (g.V : ℝ) ^ (7 / 2 : ℝ) * g.Y * max 1 ((g.R ^ 2 / g.Q) ^ (7 / 64 : ℝ))

end SharedShortFrozenFamilyData
end
end Erdos287.PairPrimeMoment
