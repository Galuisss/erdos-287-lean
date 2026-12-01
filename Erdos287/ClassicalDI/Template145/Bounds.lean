import Erdos287.ClassicalDI.Template145.Construction
import Erdos287.TemplateParameterBounds

/-! Uniform height, modulus and distance-scale bounds for 145-group templates. -/

namespace Erdos287.ClassicalDI.Template145

theorem groupTemplateDiameter_le_source (L : ℕ) :
    groupTemplateDiameter L ≤ sourceTemplateDiameter (145 * L) := by
  have hV : groupTemplatePositionBound L ≤ 146 * (1000000 * (145 * L)) := by
    dsimp [groupTemplatePositionBound, groupTemplateSpacing]
    omega
  unfold groupTemplateDiameter sourceTemplateDiameter templateSelectionDiameter
    templateSelectionScale groupTemplateCongruence groupTemplateRoot
  gcongr

theorem groupTemplateDiameter_le_two_pow {L : ℕ} (hk : 1000000 ≤ 145 * L) :
    groupTemplateDiameter L ≤ 2 ^ (6 * (145 * L) ^ 6) :=
  (groupTemplateDiameter_le_source L).trans (sourceTemplateDiameter_le_two_pow _ hk)

theorem groupTemplateDiameter_pos {L : ℕ} (hL : 0 < L) :
    0 < groupTemplateDiameter L := by
  unfold groupTemplateDiameter templateSelectionDiameter
  exact Nat.mul_pos (groupTemplateScale_pos hL) (by omega)

theorem groupTemplateDistanceScale_le_diameter (L : ℕ) :
    groupTemplateDistanceScale L ≤ groupTemplateDiameter L := by
  unfold groupTemplateDistanceScale groupTemplateDiameter templateSelectionDiameter
  apply Nat.mul_le_mul_left
  dsimp [groupTemplatePositionBound]
  omega

namespace GroupedTemplateConstruction

variable {L : ℕ} (G : GroupedTemplateConstruction L)

theorem height_ge_two (hL : 0 < L) : 2 ≤ G.template.height := by
  let i : Fin (145 * L) := ⟨0, by omega⟩
  let j : Fin (145 * L) := ⟨1, by omega⟩
  have hi := G.template.positive i
  have hij := G.template.increasing (show i < j by change (0 : ℕ) < 1; omega)
  have hj := G.template.point_le_height j
  omega

theorem height_le_dyadic (hk : 1000000 ≤ 145 * L) :
    G.template.height ≤ 2 ^ (3 * (145 * L) ^ 8 + 1) := by
  exact G.template.height_le_dyadic_of_translation (by omega) G.selected
    G.selected_increasing
    (Nat.succ_le_of_lt (groupTemplateDiameter_pos (by omega)))
    G.selected_bound G.point_eq G.translate_bound (groupTemplateDiameter_le_two_pow hk)

theorem modulus_le_dyadic (hk : 1000000 ≤ 145 * L) :
    G.template.modulus ≤ 2 ^ ((145 * L) ^ 10) :=
  G.template.modulus_le_dyadic_of_height (by omega) (G.height_le_dyadic hk)

theorem uniform_bounds (hk : 1000000 ≤ 145 * L) :
    1 ≤ groupTemplateDistanceScale L ∧
      groupTemplateDistanceScale L ≤ 2 ^ (6 * (145 * L) ^ 6) ∧
      G.template.height ≤ 2 ^ (3 * (145 * L) ^ 8 + 1) ∧
      G.template.modulus ≤ 2 ^ ((145 * L) ^ 10) :=
  ⟨groupTemplateDistanceScale_pos (by omega),
    (groupTemplateDistanceScale_le_diameter L).trans (groupTemplateDiameter_le_two_pow hk),
    G.height_le_dyadic hk, G.modulus_le_dyadic hk⟩

end GroupedTemplateConstruction

theorem exists_actual_template : Nonempty (GroupedTemplateConstruction blockSize) :=
  exists_groupedTemplateConstruction blockSize_pos

theorem actual_dimension : 145 * blockSize = sieveDimension := rfl

theorem actual_template_bounds (G : GroupedTemplateConstruction blockSize) :
    1 ≤ groupTemplateDistanceScale blockSize ∧
      groupTemplateDistanceScale blockSize ≤ 2 ^ (6 * sieveDimension ^ 6) ∧
      G.template.height ≤ 2 ^ (3 * sieveDimension ^ 8 + 1) ∧
      G.template.modulus ≤ 2 ^ (sieveDimension ^ 10) := by
  exact G.uniform_bounds sieveDimension_ge_million

end Erdos287.ClassicalDI.Template145
