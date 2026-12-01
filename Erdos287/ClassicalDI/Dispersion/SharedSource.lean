import Erdos287.ClassicalDI.Dispersion.DensityLabels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenPhysical

namespace Erdos287.ClassicalDI.Dispersion
noncomputable section
open Finset SieveModel Erdos287.PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 actualDensityLabels retainedAuxiliaryRoots
  SieveModel.preCutoff SieveModel.markedCoefficients sharedShortSquaredKernelSource

def zeroModeFixedModulus (A : IntegerTemplate sieveDimension) (i : Fin sieveDimension) : ℕ :=
  A.primeSlopes i * SieveModel.modulus A

theorem zeroModeFixedModulus_pos (A : IntegerTemplate sieveDimension) (i : Fin sieveDimension) :
    0 < zeroModeFixedModulus A i := Nat.mul_pos (A.primeSlopes_pos i) (SieveModel.modulus_pos A)

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelOverlap (l z : ActualDensityLabel A e N Aux WF 1) : ℕ :=
  Nat.gcd (l.val.1 * l.val.2) (z.val.1 * z.val.2)

def actualSharedLabelAuxPrimitive (l z : ActualDensityLabel A e N Aux WF 1) : ℕ :=
  l.val.1 / Nat.gcd (actualSharedLabelOverlap l z) l.val.1

def actualSharedLabelLongPrimitive (l z : ActualDensityLabel A e N Aux WF 1) : ℕ :=
  l.val.2 / Nat.gcd (actualSharedLabelOverlap l z) l.val.2

def actualSharedLabelFixedModulus (l z : ActualDensityLabel A e N Aux WF 1) : ℕ :=
  A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * actualSharedLabelOverlap l z

def actualSharedLabelExpandedClassPeriod (l z : ActualDensityLabel A e N Aux WF 1) (dL dR : ℕ) : ℕ :=
  actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR) *
    (actualSharedLabelAuxPrimitive z l * dL)

def actualSharedLabelStaticPeriod (l z : ActualDensityLabel A e N Aux WF 1) (short : ℕ) : ℕ :=
  (zeroModeFixedModulus A (e (.inl 0)) * actualSharedLabelOverlap l z) *
    ((l.val.1 * l.val.2) / actualSharedLabelOverlap l z) *
    ((z.val.1 * z.val.2) / actualSharedLabelOverlap z l) * short

theorem actualSharedLabelOverlap_pos (l z : ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelOverlap l z :=
  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.pos_of_ne_zero (actualDensityLabel_good l).1.ne_zero)
    (Nat.pos_of_mul_pos_right (actualDensityLabel_good l).2.2.2.1))

theorem actualSharedLabelAuxPrimitive_pos (l z : ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelAuxPrimitive l z := by
  have ha := Nat.pos_of_ne_zero (actualDensityLabel_good l).1.ne_zero
  exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ ha)

theorem actualSharedLabelLongPrimitive_pos (l z : ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelLongPrimitive l z := by
  have hr := Nat.pos_of_mul_pos_right (actualDensityLabel_good l).2.2.2.1
  exact Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hr)

theorem actualSharedLabelFixedModulus_pos (l z : ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelFixedModulus l z :=
  Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos _) (zeroModeFixedModulus_pos A (e (.inl 0))))
    (actualSharedLabelOverlap_pos l z)

theorem actualSharedLabelExpandedClassPeriod_pos (l z : ActualDensityLabel A e N Aux WF 1)
    (dL dR : ℕ) [NeZero dL] [NeZero dR] : 0 < actualSharedLabelExpandedClassPeriod l z dL dR :=
  Nat.mul_pos (Nat.mul_pos (actualSharedLabelFixedModulus_pos l z)
    (Nat.mul_pos (actualSharedLabelAuxPrimitive_pos l z) (NeZero.pos dR)))
    (Nat.mul_pos (actualSharedLabelAuxPrimitive_pos z l) (NeZero.pos dL))


def actualSharedLabelClass (l z : ActualDensityLabel A e N Aux WF 1) : SharedShortLabelClass :=
  let g := actualSharedLabelOverlap l z
  ⟨g, Nat.gcd g l.val.1, Nat.gcd g z.val.1, Nat.gcd g l.val.2, Nat.gcd g z.val.2⟩

def actualSharedLabelClasses (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1)) :
    Finset SharedShortLabelClass := P.image (fun p ↦ actualSharedLabelClass p.1 p.2)

theorem actualSharedLabelClass_mem_carrier (l z : ActualDensityLabel A e N Aux WF 1) (B : ℕ)
    (hB : actualSharedLabelOverlap l z ≤ B) : actualSharedLabelClass l z ∈ sharedShortLabelClassCarrier B := by
  have hg := actualSharedLabelOverlap_pos l z
  have hbound (v : ℕ) (hv : 0 < v) : Nat.gcd (actualSharedLabelOverlap l z) v ∈ Icc 1 B :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ hv, (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ v)).trans hB⟩
  exact (mem_sharedShortLabelClassCarrier B _).mpr
    ⟨mem_Icc.mpr ⟨hg, hB⟩, hbound _ (Nat.pos_of_ne_zero (actualDensityLabel_good l).1.ne_zero),
      hbound _ (Nat.pos_of_ne_zero (actualDensityLabel_good z).1.ne_zero),
      hbound _ (Nat.pos_of_mul_pos_right (actualDensityLabel_good l).2.2.2.1),
      hbound _ (Nat.pos_of_mul_pos_right (actualDensityLabel_good z).2.2.2.1)⟩

theorem actualSharedLabelClasses_card_le
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1)) (B : ℕ)
    (hB : ∀ p ∈ P, actualSharedLabelOverlap p.1 p.2 ≤ B) : (actualSharedLabelClasses P).card ≤ B ^ 5 := by
  apply (card_le_card ?_).trans (sharedShortLabelClassCarrier_card B)
  intro c hc
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
  exact actualSharedLabelClass_mem_carrier p.1 p.2 B (hB p hp)

theorem actualSharedLabelClasses_sum {E : Type*} [AddCommMonoid E]
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (F : ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1 → E) :
    (∑ p ∈ P, F p) = ∑ c ∈ actualSharedLabelClasses P,
      ∑ p ∈ P.filter (fun p ↦ actualSharedLabelClass p.1 p.2 = c), F p :=
  (sum_fiberwise_of_maps_to (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩) F).symm


def actualSharedLabelSquaredSource (Ns Hs : Finset ℕ)
    (l z : ActualDensityLabel A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℂ := by
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  exact sharedShortSquaredKernelSource (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m)
    (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL))
    (actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR)) (actualSharedLabelLongPrimitive l z)
    Ns Hs (t * ℓ * actualSharedLabelExpandedClassPeriod l z dL dR) (actualSharedLabelExpandedClassPeriod l z dL dR)
    β τ x y scale


theorem actualSharedLabelSquaredSource_re_nonneg (Ns Hs : Finset ℕ)
    (l z : ActualDensityLabel A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hℓ : 0 < ℓ)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    0 ≤ (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ β τ x y scale).re := by
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  unfold actualSharedLabelSquaredSource
  exact sharedShortSquaredKernelSource_re_nonneg
    (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m) (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL))
    (actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR)) (actualSharedLabelLongPrimitive l z)
    Ns Hs (t * ℓ) (actualSharedLabelExpandedClassPeriod l z dL dR) (Nat.mul_pos ht hℓ)
    (actualSharedLabelExpandedClassPeriod_pos l z dL dR) β τ x y scale


theorem actualSharedLabelSquaredSource_frozen (Ns Hs : Finset ℕ)
    (l z : ActualDensityLabel A e N Aux WF 1) (cl : SharedShortLabelClass)
    (hcl : actualSharedLabelClass l z = cl) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ β τ x y scale).re =
      sharedShortFrozenLabelSource
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl Ns Hs dL dR m t ℓ l.val.1 z.val.1 l.val.2 z.val.2 β τ x y scale := by
  have hg := congrArg SharedShortLabelClass.overlap hcl
  have ha₁ := congrArg SharedShortLabelClass.auxLeft hcl
  have ha₂ := congrArg SharedShortLabelClass.auxRight hcl
  have hb₁ := congrArg SharedShortLabelClass.mainLeft hcl
  have hb₂ := congrArg SharedShortLabelClass.mainRight hcl
  change actualSharedLabelOverlap l z = cl.overlap at hg
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.1 = cl.auxLeft at ha₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.1 = cl.auxRight at ha₂
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.2 = cl.mainLeft at hb₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.2 = cl.mainRight at hb₂
  rw [hg] at ha₁ ha₂ hb₁ hb₂
  have hov : actualSharedLabelOverlap z l = actualSharedLabelOverlap l z := Nat.gcd_comm _ _
  have hdiv₁ : cl.auxLeft ∣ l.val.1 := ha₁ ▸ Nat.gcd_dvd_right _ _
  have hdiv₂ : cl.auxRight ∣ z.val.1 := ha₂ ▸ Nat.gcd_dvd_right _ _
  have hJ : actualSharedLabelExpandedClassPeriod l z dL dR =
      sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl.auxLeft cl.auxRight dL dR l.val.1 z.val.1 := by
    rw [sharedShortMappedClassPeriod_eq _ _ _ _ _ _ _ hdiv₁ hdiv₂]
    simp only [actualSharedLabelExpandedClassPeriod, actualSharedLabelFixedModulus,
      actualSharedLabelAuxPrimitive, hov, hg, ha₁, ha₂]
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  unfold actualSharedLabelSquaredSource sharedShortFrozenLabelSource
  rw [← hJ]
  have hC : (z.val.2 / cl.mainRight) * m = (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m : ℕ) := by
    simp only [sharedWFNativeC, PNat.mk_coe, actualSharedLabelLongPrimitive, hov, hg, hb₂]
  have hV : (z.val.1 / cl.auxRight) * dL = (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL) : ℕ) := by
    simp only [sharedWFNativeV, PNat.mk_coe, actualSharedLabelAuxPrimitive, hov, hg, ha₂]
  rw [hC, hV, sharedShortNatSquaredSource_eq]
  simp only [actualSharedLabelFixedModulus, actualSharedLabelAuxPrimitive,
    actualSharedLabelLongPrimitive, hg, ha₁, hb₁]


theorem actualSharedLabelSquaredSource_frozen_physical (Ns Hs : Finset ℕ)
    (l z : ActualDensityLabel A e N Aux WF 1) (cl : SharedShortLabelClass)
    (hcl : actualSharedLabelClass l z = cl) {G : ℝ} (hG : (Nat.gcd l.val.1 z.val.1 : ℝ) ≤ G)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ (β l.val.1 z.val.1 t) τ x y scale).re =
      sharedShortFrozenPhysicalSource
        (A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Ns Hs dL dR m t ℓ l.val.1 z.val.1 (l.val.2 / cl.mainLeft) (z.val.2 / cl.mainRight) β τ x y scale := by
  rw [actualSharedLabelSquaredSource_frozen Ns Hs l z cl hcl]
  have hg := congrArg SharedShortLabelClass.overlap hcl
  have ha₁ := congrArg SharedShortLabelClass.auxLeft hcl
  have ha₂ := congrArg SharedShortLabelClass.auxRight hcl
  change actualSharedLabelOverlap l z = cl.overlap at hg
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.1 = cl.auxLeft at ha₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.1 = cl.auxRight at ha₂
  rw [hg] at ha₁ ha₂
  have htag : sharedShortAuxClassTag cl G l.val.1 z.val.1 := ⟨ha₁, ha₂, hG⟩
  unfold sharedShortFrozenLabelSource sharedShortFrozenPhysicalSource sharedShortAuxClassCoefficient
  simp only [ite_eq_left htag]


end
end Erdos287.ClassicalDI.Dispersion
