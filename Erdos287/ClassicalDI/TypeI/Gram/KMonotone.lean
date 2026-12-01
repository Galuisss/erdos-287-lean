import Erdos287.ClassicalDI.CorrectedBound.Gain

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open CorrectedBound

theorem correctedKSq_mono {U V W C D U' V' W' C' D' : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hUU : U ≤ U') (hVV : V ≤ V') (hWW : W ≤ W') (hCC : C ≤ C') (hDD : D ≤ D') :
    correctedKSq U V W C D ≤ correctedKSq U' V' W' C' D' := by
  have hU' := hU.trans hUU
  have hV' := hV.trans hVV
  have hW' := hW.trans hWW
  have hC' := hC.trans hCC
  have hD' := hD.trans hDD
  unfold correctedKSq
  gcongr

end

end Erdos287.ClassicalDI.TypeI.Gram
