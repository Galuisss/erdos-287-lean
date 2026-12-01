import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.GramCompletion
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.PositiveLift
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Index

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

 theorem typeISecondCutoffSquareSource_nat_majorant (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ)
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) (u : ℕ+)
    (Cbox Ns : Finset ℕ) (hCb : ∀ c ∈ Cbox, C ≤ c ∧ (c : ℝ) ≤ 2 * C)
    (hNb : ∀ n ∈ Ns, D ≤ n ∧ (n : ℝ) ≤ 2 * D) :
    (∑ c ∈ Cbox, ∑ n ∈ Ns,
      ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A ((u : ℕ) * n)‖ ^ 2) ≤
      ‖typeISecondCutoffSquareSource f d R₀ H₀ ξ R H F α β A
        (DICutoff.schwartzPhi DICutoff.order) D C u (typeISecondCompactPNats C)‖ := by
  classical
  have hcp (c : ℕ) (hc : c ∈ Cbox) : 0 < c := by
    exact_mod_cast hC.trans_le (hCb c hc).1
  have hsub : positiveNatLift Cbox hcp ⊆ typeISecondCompactPNats C := by
    intro c hc
    have hc' := (mem_positiveNatLift Cbox hcp c).mp hc
    apply mem_subtype.mpr
    refine mem_Icc.mpr ⟨c.property, ?_⟩
    have hh : (c : ℝ) ≤ (⌈5 * C⌉₊ : ℝ) :=
      (hCb c hc').2.trans ((by linarith only [hC] : 2 * C ≤ 5 * C).trans (Nat.le_ceil _))
    exact_mod_cast hh
  have hh := typeISecondCutoffSquareSource_majorant f d R₀ H₀ ξ R H F α β A hD hC u
    (typeISecondCompactPNats C) (positiveNatLift Cbox hcp) Ns hsub
    (fun c hc ↦ hCb c ((mem_positiveNatLift Cbox hcp c).mp hc)) hNb
  rwa [positiveNatLift_sum Cbox hcp (fun c : ℕ ↦ ∑ n ∈ Ns,
    ‖typeIFirstPrincipalMellinRow f d R₀ H₀ ξ R H F α β c A ((u : ℕ) * n)‖ ^ 2)] at hh

end

end Erdos287.PairPrimeMoment
