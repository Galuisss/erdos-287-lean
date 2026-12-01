import Erdos287.FactorableUpper.RosserCubic
import Erdos287.FactorableUpper.CodedDetection

/-! Explicit finite Fourier rows for every ordering and cubic Rosser constraint. -/

open Finset
open scoped Classical

namespace Erdos287.FactorableUpper

noncomputable section

open Chen.LinearSieve (rosserTerms)

attribute [local irreducible] sieveDimension M26

/-- One row for each adjacent order, and one for each even cubic prefix. -/
abbrev RosserRow (j : ℕ) :=
  {i : Fin j // i.val + 1 < j} ⊕ {i : Fin j // Even i.val}

theorem rosserRow_card_le (j : ℕ) : Fintype.card (RosserRow j) ≤ 2 * j := by
  rw [Fintype.card_sum]
  have h₁ := Fintype.card_subtype_le (fun i : Fin j => i.val + 1 < j)
  have h₂ := Fintype.card_subtype_le (fun i : Fin j => Even i.val)
  simp only [Fintype.card_fin] at h₁ h₂
  omega

/-- Natural cubic exponents, including the current prime three times. -/
def cubicRowExponent {j : ℕ} (i ℓ : Fin j) : ℕ :=
  (if ℓ < i then 1 else 0) + (if ℓ = i then 3 else 0)

theorem cubicRowExponent_sum {j : ℕ} (i : Fin j) :
    (∑ ℓ, cubicRowExponent i ℓ) = i.val + 3 := by
  simp only [cubicRowExponent, sum_add_distrib]
  have hf : (univ.filter (fun ℓ : Fin j => ℓ < i)) = Iio i := by ext ℓ; simp
  have hs : (∑ ℓ : Fin j, if ℓ < i then (1 : ℕ) else 0) = i.val := by
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one, hf, Fin.card_Iio]
  simp [hs]

theorem cubicRowExponent_sum_le {j : ℕ} (i : Fin j) :
    (∑ ℓ, cubicRowExponent i ℓ) ≤ j + 2 := by rw [cubicRowExponent_sum]; omega

theorem cubicRow_product {j : ℕ} (p : Fin j → ℕ) (i : Fin j) :
    (∏ ℓ, p ℓ ^ cubicRowExponent i ℓ) =
      ((List.ofFn p).take i.val).prod * p i ^ 3 := by
  simp only [cubicRowExponent, pow_add, prod_mul_distrib]
  have hfirst : (∏ ℓ, p ℓ ^ (if ℓ < i then 1 else 0)) =
      ∏ ℓ : Fin j with ℓ.val < i.val, p ℓ := by
    rw [prod_filter]
    apply prod_congr rfl
    intro ℓ hℓ
    change p ℓ ^ (if ℓ < i then 1 else 0) = if ℓ < i then p ℓ else 1
    split_ifs <;> simp
  have hlast : (∏ ℓ, p ℓ ^ (if ℓ = i then 3 else 0)) = p i ^ 3 := by
    calc
      _ = ∏ ℓ, if ℓ = i then p ℓ ^ 3 else 1 := by
        apply prod_congr rfl
        intro ℓ hℓ
        split_ifs <;> simp
      _ = _ := by simp
  rw [hfirst, hlast, List.prod_take_ofFn]

variable {q : ℕ} [NeZero q]

/-- Integer start of each cyclic interval. -/
def rosserRowStart {j : ℕ} : RosserRow j → ℤ
  | .inl _ => 1
  | .inr _ => 0

/-- Length of each cyclic interval. -/
def rosserRowLength {j : ℕ} (N D : ℝ) : RosserRow j → ℕ
  | .inl _ => codeModulus N / 2
  | .inr _ => codeThreshold N D + 1

/-- Matrix of signed order rows and natural cubic exponent rows. -/
def rosserRowMatrix {j : ℕ} (q : ℕ) : RosserRow j → Fin j → ZMod q
  | .inl i, ℓ => (if ℓ = i.val then 1 else 0) -
      (if ℓ = ⟨i.val.val + 1, i.property⟩ then 1 else 0)
  | .inr i, ℓ => (cubicRowExponent i.val ℓ : ZMod q)

def rosserRowCondition {j : ℕ} (D : ℝ) (p : Fin j → ℕ) : RosserRow j → Prop
  | .inl i => p ⟨i.val.val + 1, i.property⟩ < p i.val
  | .inr i => (((List.ofFn p).take i.val.val).prod : ℝ) * (p i.val : ℝ) ^ 3 < D

theorem rosserRowMatrix_order {j : ℕ} (i : {i : Fin j // i.val + 1 < j}) (x : Fin j → ZMod q) :
    (∑ ℓ, rosserRowMatrix q (.inl i) ℓ * x ℓ) =
      x i.val - x ⟨i.val.val + 1, i.property⟩ := by
  simp only [rosserRowMatrix, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp

theorem rosserRowMatrix_cubic {j : ℕ} (i : {i : Fin j // Even i.val})
    (J : ℕ) (p : Fin j → ℕ) :
    (∑ ℓ, rosserRowMatrix q (.inr i) ℓ * (logCode J (p ℓ) : ZMod q)) =
      (codeLinear J (cubicRowExponent i.val) p : ZMod q) := by
  simp only [rosserRowMatrix, codeLinear, Nat.cast_sum, Nat.cast_mul]

theorem rosserRowLength_le_M26 {j : ℕ} {D N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : 1 < D) (hDN : D ≤ N)
    (r : RosserRow j) : rosserRowLength N D r ≤ codeModulus N := by
  cases r with
  | inl i => exact Nat.div_le_self _ _
  | inr i =>
    have h := codeThreshold_no_wrap_M26 hN hD hDN
    change codeThreshold N D + 1 ≤ codeModulus N
    omega

/-- Each row detects its exact integer order or strict cubic product. -/
theorem rosserRow_detection_M26 {j : ℕ} (p : Fin j → ℕ)
    (hp : ∀ i, 1 ≤ p i) {D N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] (hpN : ∀ i, (p i : ℝ) ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) (hj : j ≤ 10 ^ 18) (r : RosserRow j) :
    intervalCount (codeModulus N) (rosserRowStart r) (rosserRowLength N D r)
      (∑ ℓ, rosserRowMatrix (codeModulus N) r ℓ *
        (logCode (codeScale N) (p ℓ) : ZMod (codeModulus N))) =
      if rosserRowCondition D p r then 1 else 0 := by
  cases r with
  | inl i =>
    rw [rosserRowMatrix_order]
    dsimp only [rosserRowStart, rosserRowLength, rosserRowCondition]
    convert (order_interval_detection_M26 hN (hp ⟨i.val.val + 1, i.property⟩) (hp i.val)
        (hpN ⟨i.val.val + 1, i.property⟩) (hpN i.val)) using 1
    split_ifs with hord
    · exact if_pos hord
    · exact if_neg hord
  | inr i =>
    rw [rosserRowMatrix_cubic]
    have hb := product_interval_detection_M26 (cubicRowExponent i.val) p hp hN hpN hD hDN
      ((cubicRowExponent_sum_le i.val).trans (by omega))
    rw [cubicRow_product] at hb
    dsimp only [rosserRowStart, rosserRowLength, rosserRowCondition]
    convert hb using 1 <;> push_cast <;> rfl

/-- The product of the actual cyclic intervals detects all Rosser
constraints, without changing any endpoint of the strict tests. -/
theorem rosserRows_detection_M26 {j : ℕ} (p : Fin j → ℕ)
    (hp : ∀ i, 1 ≤ p i) {D N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] (hpN : ∀ i, (p i : ℝ) ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) (hj : j ≤ 10 ^ 18) :
    (∏ r : RosserRow j,
      intervalCount (codeModulus N) (rosserRowStart r) (rosserRowLength N D r)
        (∑ ℓ, rosserRowMatrix (codeModulus N) r ℓ *
          (logCode (codeScale N) (p ℓ) : ZMod (codeModulus N)))) =
      if ∀ r : RosserRow j, rosserRowCondition D p r then 1 else 0 := by
  simp_rw [rosserRow_detection_M26 p hp hN hpN hD hDN hj]
  simp only [prod_boole, mem_univ, forall_const]

/-- Adjacent strict order is exactly strict decrease on a finite tuple. -/
theorem strictAnti_iff_tuple_adjacent {j : ℕ} (p : Fin j → ℕ) :
    StrictAnti p ↔ ∀ (i : Fin j) (hi : i.val + 1 < j), p ⟨i.val + 1, hi⟩ < p i := by
  cases j with
  | zero => simp [StrictAnti]
  | succ j =>
    rw [Fin.strictAnti_iff_succ_lt]
    constructor
    · intro h i hi
      let k : Fin j := ⟨i.val, by omega⟩
      have hk := h k
      convert hk using 1 <;> apply congrArg p <;> apply Fin.ext <;> rfl
    · intro h i
      exact h i.castSucc i.succ.isLt

/-- All rows together express the descending tuple and all tested cubic
prefixes as ordinary finite mathematical constraints. -/
theorem rosserRow_conditions_iff {j : ℕ} (D : ℝ) (p : Fin j → ℕ) :
    (∀ r : RosserRow j, rosserRowCondition D p r) ↔
      (List.ofFn p).Pairwise (· > ·) ∧
        ∀ i : Fin j, Even i.val →
          (((List.ofFn p).take i.val).prod : ℝ) * (p i : ℝ) ^ 3 < D := by
  have horder : (List.ofFn p).Pairwise (· > ·) ↔ StrictAnti p := List.pairwise_ofFn
  constructor
  · intro h
    refine ⟨horder.mpr ((strictAnti_iff_tuple_adjacent p).mpr ?_), ?_⟩
    · intro i hi
      exact h (.inl ⟨i, hi⟩)
    · intro i hi
      exact h (.inr ⟨i, hi⟩)
  · rintro ⟨hpair, hcubic⟩ r
    cases r with
    | inl i => exact (strictAnti_iff_tuple_adjacent p).mp (horder.mp hpair) i.val i.property
    | inr i => exact hcubic i.val i.property

theorem rosserCubic_ofFn_iff {j : ℕ} (D : ℝ) (p : Fin j → ℕ) :
    (∀ (i : ℕ) (hi : i < (List.ofFn p).length), Even i →
      (((List.ofFn p).take i).prod : ℝ) * ((List.ofFn p)[i] : ℝ) ^ 3 < D) ↔
    ∀ i : Fin j, Even i.val →
      (((List.ofFn p).take i.val).prod : ℝ) * (p i : ℝ) ^ 3 < D := by
  constructor
  · intro h i hi
    have hh := h i.val (by simpa using i.isLt) hi
    simpa only [List.getElem_ofFn] using hh
  · intro h i hi heven
    have hi' : i < j := by simpa only [List.length_ofFn] using hi
    have hh := h ⟨i, hi'⟩ heven
    simpa only [List.getElem_ofFn] using hh

/-- Prime and outer-cutoff restrictions are carried independently by
the one-prime factors; the rows encode exactly the remaining membership. -/
theorem mem_rosserTerms_ofFn_iff_rows (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {j : ℕ} (p : Fin j → ℕ) (z : ℕ) (D : ℝ)
    (hpP : ∀ i, p i ∈ P) (hpz : ∀ i, p i < z) :
    List.ofFn p ∈ rosserTerms P z true D ↔ ∀ r : RosserRow j, rosserRowCondition D p r := by
  rw [mem_rosserTerms_upper_iff P hP, rosserRow_conditions_iff]
  have hmem : ∀ q ∈ List.ofFn p, q ∈ P ∧ q < z := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨hpP i, hpz i⟩
  rw [rosserCubic_ofFn_iff]
  exact and_congr_right (fun _ => and_iff_right hmem)

/-- The explicit row product is the indicator of the actual constructed
Rosser strings on every supported prime tuple. -/
theorem rosserRows_membership_detection_M26 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {j : ℕ} (p : Fin j → ℕ)
    (hpP : ∀ i, p i ∈ P) (z : ℕ) (hpz : ∀ i, p i < z)
    {D N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] (hpN : ∀ i, (p i : ℝ) ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) (hj : j ≤ 10 ^ 18) :
    (∏ r : RosserRow j,
      intervalCount (codeModulus N) (rosserRowStart r) (rosserRowLength N D r)
        (∑ ℓ, rosserRowMatrix (codeModulus N) r ℓ *
          (logCode (codeScale N) (p ℓ) : ZMod (codeModulus N)))) =
      if List.ofFn p ∈ rosserTerms P z true D then 1 else 0 := by
  rw [rosserRows_detection_M26 p (fun i => (hP (p i) (hpP i)).one_le) hN hpN hD hDN hj]
  congr 1
  exact propext (mem_rosserTerms_ofFn_iff_rows P hP p z D hpP hpz).symm

end

end Erdos287.FactorableUpper
