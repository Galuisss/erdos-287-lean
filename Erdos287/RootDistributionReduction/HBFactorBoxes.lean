import Erdos287.RootDistributionReduction.RootPrefixAbel

namespace Erdos287.PairPrimeMoment

noncomputable section

def dyadicArithmeticFactor (f : ArithmeticFunction ℝ) (b : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ∈ Finset.Ico (2 ^ b) (2 ^ (b + 1)) then f n else 0, by
    have hpow : ¬2 ^ b ≤ 0 := not_le_of_gt (Nat.two_pow_pos b)
    simp only [Finset.mem_Ico, hpow, false_and, ite_false]⟩

theorem arithmetic_sum_apply {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty, ArithmeticFunction.zero_apply]
  | insert i S hi ih => rw [Finset.sum_insert hi, ArithmeticFunction.add_apply, ih, Finset.sum_insert hi]

theorem dyadicArithmeticFactor_sum {B n : ℕ} (hn : n ≤ B) (f : ArithmeticFunction ℝ) :
    ∑ b ∈ Finset.range (Nat.log 2 B + 1), dyadicArithmeticFactor f b n = f n := by
  classical
  by_cases hn0 : n = 0
  · subst n
    simp only [ArithmeticFunction.map_zero, Finset.sum_const_zero]
  have hb : Nat.log 2 n ∈ Finset.range (Nat.log 2 B + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hn))
  have hbox := (Nat.log_eq_iff (Or.inr ⟨by omega, hn0⟩) : Nat.log 2 n = Nat.log 2 n ↔ _).mp rfl
  rw [Finset.sum_eq_single (Nat.log 2 n)]
  · exact ite_eq_left (Finset.mem_Ico.mpr hbox)
  · intro b hb hne
    apply ite_eq_right
    intro hnbox
    have he := Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp hnbox).1 (Finset.mem_Ico.mp hnbox).2
    exact hne he.symm
  · exact fun hnot ↦ (hnot hb).elim

theorem arithmetic_prod_congr_upto {ι : Type*} (S : Finset ι) (f g : ι → ArithmeticFunction ℝ)
    (B : ℕ) (hfg : ∀ i ∈ S, ∀ n ≤ B, f i n = g i n) :
    ∀ n ≤ B, (∏ i ∈ S, f i) n = (∏ i ∈ S, g i) n := by
  classical
  induction S using Finset.induction with
  | empty => intro n hn; rfl
  | insert i S hi ih =>
    intro n hn
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hleft : p.1 ≤ B := (Nat.le_of_dvd hnpos ⟨p.2, hprod.symm⟩).trans hn
    have hright : p.2 ≤ B := (Nat.le_of_dvd hnpos ⟨p.1, by rw [mul_comm]; exact hprod.symm⟩).trans hn
    rw [hfg i (Finset.mem_insert_self _ _) _ hleft,
      ih (fun a ha ↦ hfg a (Finset.mem_insert_of_mem ha)) _ hright]

def factorBoxVectors (r B : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun _ ↦ Finset.range (Nat.log 2 B + 1))

theorem arithmetic_prod_eq_box_sum {r B n : ℕ} (f : Fin r → ArithmeticFunction ℝ) (hn : n ≤ B) :
    (∏ i, f i) n =
      ∑ box ∈ factorBoxVectors r B, (∏ i, dyadicArithmeticFactor (f i) (box i)) n := by
  classical
  have hprod := arithmetic_prod_congr_upto Finset.univ f
    (fun i ↦ ∑ b ∈ Finset.range (Nat.log 2 B + 1), dyadicArithmeticFactor (f i) b) B
    (fun i hi m hm ↦ by rw [arithmetic_sum_apply, dyadicArithmeticFactor_sum hm]) n hn
  rw [hprod]
  have he := Finset.prod_univ_sum (fun _ : Fin r ↦ Finset.range (Nat.log 2 B + 1))
    (fun i b ↦ dyadicArithmeticFactor (f i) b)
  rw [he, arithmetic_sum_apply]
  rfl

def hbBoxLeft (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) : ArithmeticFunction ℝ :=
  ∏ i ∈ selection, dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] (box i)

def hbBoxRight (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) : ArithmeticFunction ℝ :=
  ∏ i ∈ selectionᶜ, dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] (box i)

theorem hb_box_product_split (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∏ i, dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] (box i)) =
      hbBoxLeft U j box selection * hbBoxRight U j box selection :=
  (Finset.prod_mul_prod_compl selection _).symm

/-- Every factor has its original μ/1/log value and a genuine dyadic interval;
each fixed box and fixed selection gives two independent convolutions. -/
theorem hbFactorSum_eq_separated_boxes (U j : ℕ) (hj : 1 ≤ j) {B m : ℕ} (hm : m ≤ B)
    (selection : (box : Fin (HeathBrown.factors U j).length → ℕ) →
      Finset (Fin (HeathBrown.factors U j).length)) :
    HeathBrown.factorSum U j m =
      ∑ box ∈ factorBoxVectors (HeathBrown.factors U j).length B,
        (hbBoxLeft U j box (selection box) * hbBoxRight U j box (selection box)) m := by
  rw [HeathBrown.factorSum_eq U hj, ← HeathBrown.factors_prod, ← Fin.prod_univ_getElem]
  rw [arithmetic_prod_eq_box_sum _ hm]
  apply Finset.sum_congr rfl
  intro box hbox
  rw [hb_box_product_split U j box (selection box)]

end

end Erdos287.PairPrimeMoment
