import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.Context
import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.SumAlgebra

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

abbrev Node (x : ℝ) : Type :=
  Σ ell : ↥(Icc 1 (cutoffBound x * cutoffBound x)),
    Bool × Σ d : ↥(Icc 1 (gcdBound x)), ↥d.val.divisors

namespace Node
variable {x : ℝ}
def ell (i : Node x) : ℕ+ := ⟨i.1.val, (mem_Icc.mp i.1.property).1⟩
def d (i : Node x) : ℕ := i.2.2.1.val
def left (i : Node x) : ℕ+ := ⟨i.2.2.2.val, Nat.pos_of_mem_divisors i.2.2.2.property⟩
def negative (i : Node x) : Bool := i.2.1

theorem d_mem (i : Node x) : i.d ∈ Icc 1 (gcdBound x) := i.2.2.1.property
theorem left_mem (i : Node x) : (i.left : ℕ) ∈ i.d.divisors := i.2.2.2.property
theorem ell_mem (i : Node x) : (i.ell : ℕ) ∈ Icc 1 (cutoffBound x * cutoffBound x) := i.1.property
end Node

namespace Context
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N x M : ℝ} {Aux WF : Finset ℕ}
  {hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N} {auxBlock mainBlock S V H Y : ℕ} {β : ℕ → ℂ}

def nodeData (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β) (i : Node x) :=
  g.supportData i.d i.d_mem i.left i.ell i.left_mem i.ell_mem i.negative

abbrev CellIndex (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β) : Type :=
  Σ i : Node x, ↥((g.nodeData i).Ps.image (g.nodeData i).periodIndex) ×
    ↥((g.nodeData i).Ts.image (fun t : ℕ+ => Nat.log 2 (t : ℕ)))

def cellData (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β) (j : g.CellIndex) :=
  (g.nodeData j.1).cell j.2.1.val j.2.2.val

def cellCoefficient (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β) (j : g.CellIndex) : ℂ :=
  (ArithmeticFunction.moebius j.1.ell : ℂ)

theorem cellCoefficient_norm (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β) (j : g.CellIndex) :
    ‖g.cellCoefficient j‖ ≤ 1 := moebius_norm_le _

/-- Exact finite dyadic subdivision of every actual gcd/common-left native node. -/
theorem node_sources_eq_cells
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β)
    (f : ArithmeticFunction ℂ) (r : ℕ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    (∑ i : Node x, (ArithmeticFunction.moebius i.ell : ℂ) *
      (g.nodeData i).unpartitionedSource f r hw hL hR) =
      ∑ j : g.CellIndex, g.cellCoefficient j * (g.cellData j).source f r hw hL hR := by
  conv_rhs => rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i hi
  rw [(g.nodeData i).unpartitionedSource_eq_cells f r hw hL hR]
  simp only [Fintype.sum_prod_type, cellCoefficient, cellData, mul_sum]
  apply finite_sum_to_subtype
  intro c hc
  apply finite_sum_to_subtype
  intro j hj
  rfl

/-- The actual period/t carrier count at each retained gcd node. -/
theorem node_cellCount_le
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β) (i : Node x) :
    ((g.nodeData i).cellCount : ℝ) ≤ (FactorableUpper.dyadicCount (x ^ (3 : ℕ)) : ℝ) ^ 2 := by
  apply (g.nodeData i).cellCount_le
  · exact g.period_cube i.d i.d_mem i.ell i.ell_mem
  · intro t ht
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast g.S_pos
    have htK : (t : ℝ) ≤ (g.nodeData i).Kt := by exact_mod_cast (g.nodeData i).t_cap t ht
    have hKV : ((g.nodeData i).Kt : ℝ) ≤ (g.nodeData i).V :=
      (g.nodeData i).window.KtS.trans (div_le_self (Nat.cast_nonneg _) hS1)
    have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le g.hx)).le
    exact (htK.trans hKV).trans ((g.nodeData i).window.V_upper.trans (by
      rw [← Real.rpow_natCast x 3]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))

/-- Every actual signed Möbius/gcd/common-left node is counted once. -/
theorem node_card (x : ℝ) : (Fintype.card (Node x) : ℝ) =
    2 * splitCost (cutoffBound x) (gcdBound x) := by
  simp only [Node, Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
  simp only [splitCost, mul_sum]
  symm
  apply finite_sum_to_subtype
  intro ell hell
  apply finite_sum_to_subtype
  intro d hd
  rfl

/-- Actual finite compatible cells, including the whole ordered-plus-star factor, have paid cost. -/
theorem two_cellIndex_card_le_cost
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β) :
    2 * (Fintype.card g.CellIndex : ℝ) ≤ finiteTransportCost x (gcdBound x) := by
  have hcard : (Fintype.card g.CellIndex : ℝ) = ∑ i : Node x, ((g.nodeData i).cellCount : ℝ) := by
    simp only [CellIndex, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
      Nat.cast_sum, Nat.cast_mul, SupportData.cellCount]
  have hbound : (Fintype.card g.CellIndex : ℝ) ≤
      (Fintype.card (Node x) : ℝ) * (FactorableUpper.dyadicCount (x ^ (3 : ℕ)) : ℝ) ^ 2 := by
    rw [hcard]
    apply (sum_le_sum (fun i _ => g.node_cellCount_le i)).trans_eq
    simp only [sum_const, card_univ, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)
  rw [node_card] at hmul
  apply hmul.trans_eq
  unfold finiteTransportCost cutoffBound
  ring

theorem two_cellIndex_card_M0
    (g : Context A e N x M Aux WF hN auxBlock mainBlock S V H Y β) :
    2 * (Fintype.card g.CellIndex : ℝ) ≤ x ^ (100 * IntervalMean.v) :=
  g.two_cellIndex_card_le_cost.trans (finiteTransportCost_M0 g.hx (gcdBound x) (Nat.floor_le_ceil _))

end Context
end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
