import Erdos287.SinglePrimeMoment.AugmentedFourier

namespace Erdos287.SinglePrimeMoment

noncomputable section

open MeasureTheory

def smallPairShuffle (X : Type*) [MeasurableSpace X] :
    ((X × ℝ) × (X × ℝ)) ≃ᵐ ((X × X) × (ℝ × ℝ)) where
  toEquiv := Equiv.prodProdProdComm X ℝ X ℝ
  measurable_toFun := by
    change Measurable (fun z : (X × ℝ) × (X × ℝ) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : (X × X) × (ℝ × ℝ) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    fun_prop

@[simp] theorem smallPairShuffle_apply (X : Type*) [MeasurableSpace X] (z : (X × ℝ) × (X × ℝ)) :
    smallPairShuffle X z = ((z.1.1, z.2.1), (z.1.2, z.2.2)) := rfl

theorem smallPairShuffle_measurePreserving (X : Type*) [MeasureSpace X] [SFinite (volume : Measure X)] :
    MeasurePreserving (smallPairShuffle X) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (X × ℝ) × (X × ℝ) ≃ᵐ X × (ℝ × (X × ℝ))) volume volume :=
    volume_preserving_prodAssoc
  have h2a : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × X) × ℝ ≃ᵐ ℝ × (X × ℝ)) volume volume :=
    volume_preserving_prodAssoc
  have h2 := (MeasurePreserving.id (volume : Measure X)).prod (MeasurePreserving.symm MeasurableEquiv.prodAssoc h2a)
  have hs : MeasurePreserving (Prod.swap : ℝ × X → X × ℝ) volume volume := Measure.measurePreserving_swap
  have h3 := (MeasurePreserving.id (volume : Measure X)).prod (hs.prod (MeasurePreserving.id (volume : Measure ℝ)))
  have h4a : MeasurePreserving (MeasurableEquiv.prodAssoc : (X × ℝ) × ℝ ≃ᵐ X × (ℝ × ℝ)) volume volume :=
    volume_preserving_prodAssoc
  have h4 := (MeasurePreserving.id (volume : Measure X)).prod h4a
  have h5a : MeasurePreserving (MeasurableEquiv.prodAssoc : (X × X) × (ℝ × ℝ) ≃ᵐ X × (X × (ℝ × ℝ))) volume volume :=
    volume_preserving_prodAssoc
  have h5 := MeasurePreserving.symm MeasurableEquiv.prodAssoc h5a
  convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1
  funext z
  rfl

theorem integral_smallPairShuffle {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace X] [SFinite (volume : Measure X)] (f : (X × X) × (ℝ × ℝ) → E) :
    (∫ z, f (smallPairShuffle X z)) = ∫ z, f z :=
  (smallPairShuffle_measurePreserving X).integral_comp' f

end

end Erdos287.SinglePrimeMoment
