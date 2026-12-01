import Erdos287.ClassicalDI.KernelData.Core
import Erdos287.ClassicalDI.KernelData.Coefficients.SmallPrime
import Erdos287.ClassicalDI.SieveModel.JointProduct
import Erdos287.ClassicalDI.Template145.Window
import Erdos287.BFMCoefficients.Finite
import Erdos287.BFMCoefficients.NumericalBudget
import Erdos287.SinglePrimeMoment.SmallJointWeight
import Erdos287.SinglePrimeMoment.SmallPrimeProduct
import Erdos287.ZeroMomentMellin.FiniteMoment
import Erdos287.KernelIntegrals.Bounds

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M0

def kernelH : ℝ := KernelData.kernelH

theorem kernelH_pos : 0 < kernelH := KernelData.kernelH_pos

theorem kernelH_coefficient_budget :
    (sieveDimension : ℝ) * kernelH * Real.log (sieveDimension + 1) ≤ 1 :=
  KernelData.kernelH_coefficient_budget

def coefficients (N : ℝ) (hN : 1 < N) : (Fin sieveDimension → ℕ) →₀ ℝ :=
  KernelData.coefficients N hN

theorem coefficients_support {N : ℝ} (hN : 1 < N) {d : Fin sieveDimension → ℕ}
    (hd : d ∈ (coefficients N hN).support) :
    (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ N ^ δ :=
  KernelData.coefficients_support hN hd

theorem abs_coefficients_le_one (N : ℝ) (hN : 1 < N) (d : Fin sieveDimension → ℕ) :
    |coefficients N hN d| ≤ 1 := KernelData.abs_coefficients_le_one N hN d

theorem coefficients_squarefree {N : ℝ} (hN : 1 < N) {d : Fin sieveDimension → ℕ}
    (hd : d ∈ (coefficients N hN).support) : ∀ i, Squarefree (d i) :=
  KernelData.coefficients_squarefree hN hd

def markedCoefficients {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : 1 < N) : (Fin n → ℕ) →₀ ℝ :=
  SinglePrimeMoment.markedCoefficients e (coefficients N hN)

theorem markedCoefficients_support {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) {d : Fin n → ℕ}
    (hd : d ∈ (markedCoefficients e N hN).support) :
    (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ N ^ δ := by
  have hs := (SinglePrimeMoment.markedCoefficients_mem_support e (coefficients N hN) d).mp hd
  obtain ⟨hp, hb⟩ := coefficients_support hN hs
  rw [SinglePrimeMoment.extendDivisor_prod] at hb
  exact ⟨fun i => by simpa only [SinglePrimeMoment.extendDivisor_retained] using hp (e (.inr i)), hb⟩

def preCutoff : ℕ := Erdos287.preSieveCutoff sieveDimension

def modulus (A : IntegerTemplate sieveDimension) : ℕ :=
  preSieveModulus preCutoff A.modulus

theorem modulus_pos (A : IntegerTemplate sieveDimension) : 0 < modulus A :=
  preSieveModulus_pos _ _

def jointSmallCoefficients {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) :
    (Fin sieveDimension → ℕ) →₀ ℝ :=
  jointProductCoefficients e (markedCoefficients e N hN)
    (KernelData.Coefficients.smallPrimeCoefficients (modulus A) (SinglePrimeMoment.rhoPrimeCutoff N)
      (δ ^ 2) N (by norm_num [δ]) hN)

def smoothI : ℝ := KernelData.smoothI
def smoothJ : ℝ := KernelData.smoothJ
def smoothL : ℝ := KernelData.smoothL

def weight (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N) (r : ℕ) : ℝ :=
  if r ≡ 0 [MOD modulus A] then A.maynardWeight (coefficients N hN) r else 0

theorem weight_nonneg (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N) (r : ℕ) :
    0 ≤ weight A N hN r := by
  unfold weight
  split_ifs
  · exact A.maynardWeight_nonneg _ _
  · exact le_rfl

def sieveSet (A : IntegerTemplate sieveDimension) (N : ℝ) : Finset ℕ :=
  Template145.finiteSieveWindow N (modulus A)

def reference (A : IntegerTemplate sieveDimension) (N : ℝ) (L R : ℕ) : ℝ :=
  ((R : ℝ) - L) * smoothL /
    ZeroMomentMellin.zeroMomentNormalizationR sieveDimension preCutoff A.modulus N

def pairReference (A : IntegerTemplate sieveDimension) (N : ℝ) : ℝ :=
  reference A N (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N)

end

end Erdos287.ClassicalDI.SieveModel
