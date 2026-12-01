import Erdos287.ClassicalDI.SharedShort.MappedFamily
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenFamilyRounded

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order

namespace MappedFamilyData
variable {x : ℝ}

def withClass (g : MappedFamilyData x) (cl : SharedShortLabelClass) (G : ℝ) : MappedFamilyData x :=
  { g with
    beta := sharedShortAuxClassCoefficient cl G g.beta
    beta_bound := fun q₁ hq₁ q₂ hq₂ t ht n hn =>
      (sharedShortAuxClassCoefficient_norm_le cl G g.beta q₁ q₂ t n).trans
        (g.beta_bound q₁ hq₁ q₂ hq₂ t ht n hn) }

end MappedFamilyData

/-- A frozen label class before deleting its determinant zero. -/
structure FrozenFamilyData (x : ℝ) where
  coefficients : MappedFamilyData x
  cl : SharedShortLabelClass
  delta : ℕ
  dL : ℕ
  dR : ℕ
  delta_pos : 0 < delta
  auxLeft_pos : 0 < cl.auxLeft
  auxRight_pos : 0 < cl.auxRight
  auxLeft_dvd : cl.auxLeft ∣ delta
  dL_pos : 0 < dL
  dR_pos : 0 < dR
  scale_eq : coefficients.scale = (delta / cl.auxLeft) * dR
  leftDiv_eq : coefficients.leftDiv = dL
  rightMul_eq : coefficients.rightMul = cl.auxRight
  J_eq : coefficients.J = sharedShortMappedClassPeriod delta cl.auxLeft cl.auxRight dL dR
  joined_support : ∀ q ∈ coefficients.A, ∀ k ∈ coefficients.K, q * k ∈ coefficients.Js

namespace FrozenFamilyData
variable {x : ℝ} (f : FrozenFamilyData x)

def mapped (G : ℝ) : MappedFamilyData x := f.coefficients.withClass f.cl G

def family (D C G : ℝ) : ℂ :=
  sharedShortFrozenSmoothedFamily D C f.delta f.cl G f.coefficients.A f.coefficients.K
    f.coefficients.Kt f.coefficients.ell f.coefficients.Ns f.coefficients.Hs
    (insert 0 f.coefficients.W) f.dL f.dR f.coefficients.beta f.coefficients.mellin
    f.coefficients.phaseLeft f.coefficients.phaseRight f.coefficients.frequency

def determinantZero (D C G : ℝ) : ℂ :=
  sharedShortFrozenSmoothedFamily D C f.delta f.cl G f.coefficients.A f.coefficients.K
    f.coefficients.Kt f.coefficients.ell f.coefficients.Ns f.coefficients.Hs
    {0} f.dL f.dR f.coefficients.beta f.coefficients.mellin
    f.coefficients.phaseLeft f.coefficients.phaseRight f.coefficients.frequency

def shell (D C G U v T : ℝ) (negativeW : Bool) : ℂ :=
  sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order) (DICutoff.schwartzPhi DICutoff.order)
    D C (typeISecondWindowPNats U) (typeISecondWindowPNats v) (sharedShortSignedWindow negativeW T)
    (typeISecondCompactPNats C) (fun u v w => (f.mapped G).B G u v w)

theorem nonzero_sameB_rounded (D C G : ℝ) (Ju Jv Jw : ℕ)
    (hU : ∀ j ∈ f.coefficients.Js,
      f.coefficients.scale * j ≤ secondHWindowEnd Ju)
    (hV : ∀ q ∈ f.coefficients.A,
      (q / f.cl.auxRight) * f.dL ≤ secondHWindowEnd Jv)
    (hW : f.coefficients.W ⊆ (DIPoisson.finiteFrequencies (secondHWindowEnd Jw)).erase 0) :
    f.family D C G - f.determinantZero D C G =
      ∑ ju ∈ range (Ju + 1), ∑ jv ∈ range (Jv + 1), ∑ negativeW : Bool,
        ∑ jw ∈ range (Jw + 1),
          f.shell D C G (secondHWindowScale ju) (secondHWindowScale jv)
            (secondHWindowScale jw) negativeW := by
  have hA (q : ℕ) (hq : q ∈ f.coefficients.A) : 0 < q :=
    f.coefficients.Q_pos.trans_le (mem_Ico.mp (f.coefficients.A_window hq)).1
  have h0 : (0 : ℤ) ∉ f.coefficients.W := by
    intro hz
    exact (f.coefficients.W_support 0 hz).1 rfl
  have he : (insert 0 f.coefficients.W).erase 0 = f.coefficients.W := erase_insert h0
  have hh := sharedShortFrozenSmoothedFamily_sub_zero_rounded D C f.delta f.cl G
    f.coefficients.A f.coefficients.K f.coefficients.Kt f.coefficients.ell
    f.coefficients.Ns f.coefficients.Hs (insert 0 f.coefficients.W) (mem_insert_self _ _)
    f.dL f.dR f.delta_pos f.auxLeft_pos f.auxRight_pos f.auxLeft_dvd
    f.dL_pos f.dR_pos hA f.coefficients.beta f.coefficients.mellin
    f.coefficients.phaseLeft f.coefficients.phaseRight f.coefficients.frequency
    f.coefficients.Js f.joined_support (fun j hj => (f.coefficients.Js_support j hj).1)
    Ju Jv Jw (by simpa only [f.scale_eq] using hU) hV (by simpa only [he] using hW)
  simpa only [family, determinantZero, shell, mapped, MappedFamilyData.B,
    MappedFamilyData.withClass, f.scale_eq, f.leftDiv_eq, f.rightMul_eq, f.J_eq, he] using hh

end FrozenFamilyData
end
end Erdos287.ClassicalDI.SharedShort
