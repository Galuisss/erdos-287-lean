import Erdos287.ClassicalDI.Dispersion.DensityLabels
import Erdos287.RootDistributionReduction.SmoothLabelSupport

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 SieveModel.coefficients SieveModel.markedCoefficients

theorem markedCoefficients_squarefree {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) {d : Fin n → ℕ} (hd : d ∈ (SieveModel.markedCoefficients e N hN).support) :
    ∀ i, Squarefree (d i) := by
  unfold SieveModel.markedCoefficients at hd
  have hs := (SinglePrimeMoment.markedCoefficients_mem_support e (SieveModel.coefficients N hN) d).mp hd
  have hf := SieveModel.coefficients_squarefree hN hs
  intro i
  simpa only [extendDivisor_retained] using hf (e (.inr i))

theorem retained_merged_label_bound {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) {d f : Fin n → ℕ}
    (hd : d ∈ (SieveModel.markedCoefficients e N hN).support)
    (hf : f ∈ (SieveModel.markedCoefficients e N hN).support) :
    ((∏ l, Nat.lcm (d l) (f l) : ℕ) : ℝ) ≤ N ^ (2 * δ) := by
  obtain ⟨hdpos, hdprod⟩ := SieveModel.markedCoefficients_support e hN hd
  obtain ⟨hfpos, hfprod⟩ := SieveModel.markedCoefficients_support e hN hf
  have hnat : (∏ l, Nat.lcm (d l) (f l)) ≤ (∏ l, d l) * ∏ l, f l := by
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun l hl => Nat.lcm_le_mul (hdpos l) (hfpos l))
  calc
    _ ≤ ((∏ l, d l : ℕ) : ℝ) * ((∏ l, f l : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ N ^ δ * N ^ δ := mul_le_mul hdprod hfprod (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans hN)]; congr 1; ring

theorem rootColumnCoefficient_aux_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ)
    (hc : rootColumnCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) f short u v aux r ≠ 0) :
    (aux : ℝ) ≤ N ^ (2 * δ) := by
  classical
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A _ e _ f short u v aux r hc).1
  have hh := mem_filter.mp hp
  have hS := mem_product.mp hh.1
  rw [← hh.2.1]
  exact retained_merged_label_bound e hN hS.1 hS.2

theorem rootColumnCoefficient_aux_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v)
    (hc : rootColumnCoefficient A U e (SieveModel.markedCoefficients e N hN) f short u v aux r ≠ 0) :
    Squarefree aux := by
  obtain ⟨p, hp⟩ := (rootColumnCoefficient_support A U e _ f short u v aux r hc).1
  have hh := (mem_retainedCRTLabelFiber A U e _ (r * short) (u * v) aux p).mp hp
  have hroot := primeClassParameter_root_conditions A U (e (.inl 0)) (e (.inl 1))
    (extendDivisor e p.1) (extendDivisor e p.2) (r * short) (u * v) hm hh.2.2.2.1 hh.2.2.2.2
  rw [← hh.2.2.1]
  exact retained_merged_product_squarefree A e hroot.1 p.1 p.2
    (markedCoefficients_squarefree e hN hh.1) (markedCoefficients_squarefree e hN hh.2.1)
    ((extendDivisor_lcm_root_iff A e p.1 p.2 _).mp hroot.2.2)

theorem rootColumnCoefficient_label_good {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N) (f : ArithmeticFunction ℂ)
    (short u v aux r : ℕ) (hm : 1 ≤ u * v)
    (hc : rootColumnCoefficient A preCutoff e (SieveModel.markedCoefficients e N hN) f short u v aux r ≠ 0) :
    poissonLabelGood A e N short aux r := by
  have hd := rootColumnCoefficient_canonical_data A preCutoff e _ f short u v aux r hm hc
  exact ⟨rootColumnCoefficient_aux_squarefree A preCutoff e hN f short u v aux r hm hc, hd.2.2.1,
    rootColumnCoefficient_aux_bound A e hN f short u v aux r hc, hd.2.1, hd.2.2.2.1, hd.2.2.2.2⟩

end

end Erdos287.ClassicalDI.Dispersion
