import Erdos287.TemplateSelection
import Erdos287.TemplateBounds
import Erdos287.ClassicalDI.Parameters

/-! The concrete 145-group CRT template and the geometry of its good edges. -/

namespace Erdos287.ClassicalDI.Template145

/-- The group number in 145 successive blocks of length `L`. -/
def consecutiveGroups (L : ℕ) (i : Fin (145 * L)) : Fin 145 := i.divNat

theorem consecutiveGroups_monotone (L : ℕ) : Monotone (consecutiveGroups L) := by
  intro i j hij
  change i.val / L ≤ j.val / L
  exact Nat.div_le_div_right hij

def groupTemplateSpacing (L : ℕ) : ℕ := 1000000 * (145 * L)

def groupTemplatePosition (L : ℕ) (i : Fin (145 * L)) : ℕ :=
  i.val + (groupTemplateSpacing L - L) * (consecutiveGroups L i).val

def groupTemplatePositionBound (L : ℕ) : ℕ := 145 * groupTemplateSpacing L

def groupTemplateRoot (L : ℕ) : ℕ := (templateSelectionCutoff (145 * L)).factorial

def groupTemplateCongruence (L : ℕ) : ℕ := groupTemplateRoot L ^ (145 * L + 1)

def groupTemplateScale (L : ℕ) : ℕ :=
  templateSelectionScale (145 * L) (groupTemplateCongruence L) (groupTemplatePositionBound L)

def groupTemplateDiameter (L : ℕ) : ℕ :=
  templateSelectionDiameter (145 * L) (groupTemplateCongruence L) (groupTemplatePositionBound L)

def groupTemplateDistanceScale (L : ℕ) : ℕ := groupTemplateScale L * groupTemplateSpacing L

theorem groupTemplateSpacing_ge (L : ℕ) : L ≤ groupTemplateSpacing L := by
  dsimp [groupTemplateSpacing]
  omega

theorem groupTemplatePosition_eq (L : ℕ) (i : Fin (145 * L)) :
    groupTemplatePosition L i =
      groupTemplateSpacing L * (consecutiveGroups L i).val + i.modNat.val := by
  have hdiv := Nat.mod_add_div i.val L
  have hmul : (groupTemplateSpacing L - L) * (i.val / L) + L * (i.val / L) =
      groupTemplateSpacing L * (i.val / L) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (groupTemplateSpacing_ge L)]
  change i.val + (groupTemplateSpacing L - L) * (i.val / L) =
    groupTemplateSpacing L * (i.val / L) + i.val % L
  omega

theorem groupTemplatePosition_strictMono (L : ℕ) : StrictMono (groupTemplatePosition L) := by
  intro i j hij
  have hg := consecutiveGroups_monotone L hij.le
  have hm := Nat.mul_le_mul_left (groupTemplateSpacing L - L) hg
  dsimp only [groupTemplatePosition]
  exact Nat.add_lt_add_of_lt_of_le hij hm

theorem groupTemplatePosition_le_bound (L : ℕ) (i : Fin (145 * L)) :
    groupTemplatePosition L i ≤ groupTemplatePositionBound L := by
  rw [groupTemplatePosition_eq]
  have hg : (consecutiveGroups L i).val < 145 := (consecutiveGroups L i).isLt
  have hr : i.modNat.val < L := i.modNat.isLt
  change i.val % L < L at hr
  have hm := Nat.mul_le_mul_left (groupTemplateSpacing L) (by omega : (consecutiveGroups L i).val ≤ 144)
  have hL := groupTemplateSpacing_ge L
  dsimp [groupTemplatePositionBound]
  omega

theorem groupTemplateScale_pos {L : ℕ} (hL : 0 < L) : 0 < groupTemplateScale L := by
  have hk : 0 < 145 * L := by omega
  have hR : 0 < groupTemplateRoot L := Nat.factorial_pos _
  have hC : 0 < groupTemplateCongruence L := pow_pos hR _
  dsimp [groupTemplateScale, templateSelectionScale]
  positivity

theorem groupTemplateDistanceScale_pos {L : ℕ} (hL : 0 < L) :
    0 < groupTemplateDistanceScale L :=
  Nat.mul_pos (groupTemplateScale_pos hL) (by dsimp [groupTemplateSpacing]; omega)

/-- The selected finite configuration and its bounded CRT translation. -/
structure GroupedTemplateConstruction (L : ℕ) where
  template : IntegerTemplate (145 * L)
  selected : Fin (145 * L) → ℕ
  translate : ℕ
  selected_increasing : StrictMono selected
  selected_positive : ∀ i, 0 < selected i
  selected_window : ∀ i,
    groupTemplateScale L * groupTemplatePosition L i ≤ selected i ∧
    selected i ≤ groupTemplateScale L * groupTemplatePosition L i + groupTemplateScale L / 100
  selected_residue : ∀ i,
    selected i ≡ groupTemplateRoot L ^ (i.val + 1) [MOD groupTemplateCongruence L]
  selected_bound : ∀ i, selected i ≤ groupTemplateDiameter L
  translate_positive : 0 < translate
  translate_bound : translate ≤ edgeModulus selected
  point_eq : ∀ i, template.point i = translate + selected i

/-- Every positive block size gives an actual arithmetic template with 145 equal groups. -/
theorem exists_groupedTemplateConstruction {L : ℕ} (hL : 0 < L) :
    Nonempty (GroupedTemplateConstruction L) := by
  obtain ⟨h, hinc, hpos, hwindow, hresidue, hbound, hlarge⟩ :=
    exists_template_point_selection (by omega : 2 ≤ 145 * L)
      (groupTemplatePosition L) (groupTemplatePosition_strictMono L)
      (groupTemplatePosition_le_bound L)
  have hsmall : ∀ p ∈ (edgeModulus h).primeFactors,
      p ≤ templateSelectionCutoff (145 * L) → ∀ i j, i < j →
        p ^ (h j - h i).factorization p ∣ h i := by
    intro p hp hpP
    have hprime := (Nat.mem_primeFactors.mp hp).1
    exact template_small_prime_condition h hinc hprime (Nat.factorial_ne_zero _)
      (Nat.dvd_factorial hprime.pos hpP) hresidue
  obtain ⟨A, t, ht, htQ, hAt⟩ := exists_integerTemplate_of_prime_conditions h hinc
    (edgeModulus_pos h hinc) (fun _ _ hij => difference_dvd_edgeModulus h hij) hsmall
    (fun p hp hpP => hlarge p (Nat.mem_primeFactors.mp hp).1 hpP)
  exact ⟨{
    template := A
    selected := h
    translate := t
    selected_increasing := hinc
    selected_positive := hpos
    selected_window := hwindow
    selected_residue := hresidue
    selected_bound := hbound
    translate_positive := ht
    translate_bound := htQ
    point_eq := hAt }⟩

namespace GroupedTemplateConstruction

variable {L : ℕ} (G : GroupedTemplateConstruction L)

/-- Translation preserves every selected edge difference. -/
theorem edgeDifference_eq {i j : Fin (145 * L)} :
    G.template.edgeDifference i j = G.selected j - G.selected i := by
  simp only [IntegerTemplate.edgeDifference, G.point_eq, Nat.add_sub_add_left]

/-- The source geometry required by the good-edge lemma. -/
theorem good_group_edge_bounds (hL : 0 < L) (i j : Fin (145 * L))
    (hij : i < j) (hlo : 39 ≤ (consecutiveGroups L j).val - (consecutiveGroups L i).val)
    (hhi : (consecutiveGroups L j).val - (consecutiveGroups L i).val ≤ 106) :
    (389999 / 10000 : ℝ) ≤
        (G.template.edgeDifference i j : ℝ) / groupTemplateDistanceScale L ∧
    (G.template.edgeDifference i j : ℝ) / groupTemplateDistanceScale L ≤
        (1060001 / 10000 : ℝ) := by
  let T := groupTemplateSpacing L
  let S₀ := groupTemplateScale L
  let gi := (consecutiveGroups L i).val
  let gj := (consecutiveGroups L j).val
  let vi := groupTemplatePosition L i
  let vj := groupTemplatePosition L j
  have hg : gi ≤ gj := consecutiveGroups_monotone L hij.le
  have hglo : (39 : ℝ) ≤ (gj : ℝ) - gi := by exact_mod_cast hlo
  have hghi : (gj : ℝ) - gi ≤ (106 : ℝ) := by exact_mod_cast hhi
  have hvi : (vi : ℝ) = (T : ℝ) * gi + i.modNat.val := by
    exact_mod_cast groupTemplatePosition_eq L i
  have hvj : (vj : ℝ) = (T : ℝ) * gj + j.modNat.val := by
    exact_mod_cast groupTemplatePosition_eq L j
  have hri : (i.modNat.val : ℝ) < L := by exact_mod_cast i.modNat.isLt
  have hrj : (j.modNat.val : ℝ) < L := by exact_mod_cast j.modNat.isLt
  have hT : (0 : ℝ) < T := by dsimp [T, groupTemplateSpacing]; positivity
  have hS : (0 : ℝ) < S₀ := by exact_mod_cast groupTemplateScale_pos hL
  have hvlo : (39 : ℝ) * T - L ≤ (vj : ℝ) - vi := by
    have hm := mul_le_mul_of_nonneg_left hglo hT.le
    nlinarith [show (0 : ℝ) ≤ j.modNat.val by positivity]
  have hvhi : (vj : ℝ) - vi ≤ (106 : ℝ) * T + L := by
    have hm := mul_le_mul_of_nonneg_left hghi hT.le
    nlinarith [show (0 : ℝ) ≤ i.modNat.val by positivity]
  have hiw := G.selected_window i
  have hjw := G.selected_window j
  have hiwlo : (S₀ : ℝ) * vi ≤ G.selected i := by exact_mod_cast hiw.1
  have hiwhi : (G.selected i : ℝ) ≤ (S₀ : ℝ) * vi + (S₀ / 100 : ℕ) := by
    exact_mod_cast hiw.2
  have hjwlo : (S₀ : ℝ) * vj ≤ G.selected j := by exact_mod_cast hjw.1
  have hjwhi : (G.selected j : ℝ) ≤ (S₀ : ℝ) * vj + (S₀ / 100 : ℕ) := by
    exact_mod_cast hjw.2
  have heps : ((S₀ / 100 : ℕ) : ℝ) ≤ (S₀ : ℝ) / 100 := by
    exact_mod_cast (Nat.cast_div_le (m := S₀) (n := 100) (α := ℝ))
  have herror : (L : ℝ) + 1 / 100 ≤ (T : ℝ) / 10000 := by
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
    dsimp [T, groupTemplateSpacing]
    push_cast
    nlinarith
  have hd : (G.template.edgeDifference i j : ℝ) =
      (G.selected j : ℝ) - G.selected i := by
    rw [G.edgeDifference_eq, Nat.cast_sub (G.selected_increasing hij).le]
  have hden : (0 : ℝ) < groupTemplateDistanceScale L := by
    exact_mod_cast groupTemplateDistanceScale_pos hL
  constructor
  · apply (le_div_iff₀ hden).mpr
    change (389999 / 10000 : ℝ) * ((S₀ * T : ℕ) : ℝ) ≤ _
    push_cast
    rw [hd]
    have hv := mul_le_mul_of_nonneg_left hvlo hS.le
    have he := mul_le_mul_of_nonneg_left herror hS.le
    nlinarith
  · apply (div_le_iff₀ hden).mpr
    change _ ≤ (1060001 / 10000 : ℝ) * ((S₀ * T : ℕ) : ℝ)
    push_cast
    rw [hd]
    have hv := mul_le_mul_of_nonneg_left hvhi hS.le
    have he := mul_le_mul_of_nonneg_left herror hS.le
    nlinarith

end GroupedTemplateConstruction

end Erdos287.ClassicalDI.Template145
