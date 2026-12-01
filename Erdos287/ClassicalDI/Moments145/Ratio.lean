import Erdos287.ClassicalDI.Certificates
import Erdos287.Moments

namespace Erdos287.ClassicalDI.Moments145

noncomputable section

abbrev momentRelativeError : ℝ := momentError

abbrev kernelRelativeError : ℝ := momentEta

def pairMomentCoefficient : ℝ := 2 / bs + 3 / 10000 + momentRelativeError

/-- The concrete error budget for the 145-group argument. -/
def groupMomentRatioBound : ℝ :=
  145 * (1 + momentRelativeError) /
      (200000 * (1 - momentRelativeError) * (1 - kernelRelativeError)) +
    pairMomentCoefficient * ((1 + momentRelativeError) * (1 + kernelRelativeError)) /
      ((1 - momentRelativeError) ^ 2 * (1 - kernelRelativeError) ^ 2)

theorem groupMomentRatioBound_lt_37163 : groupMomentRatioBound < 37163 / 10000 := by
  norm_num [groupMomentRatioBound, pairMomentCoefficient, momentRelativeError, kernelRelativeError, momentError, momentEta, bs]

theorem groupMomentRatioBound_lt : groupMomentRatioBound < 145 / 39 :=
  groupMomentRatioBound_lt_37163.trans (by norm_num)

/-- Raw zero-, first-, and second-moment bounds give the source's normalized ratio. -/
theorem groupMomentRatio_le_of_raw_moments (Z P Q Z₀ T : ℝ)
    (hZ₀ : 0 < Z₀) (hT : 200000 ≤ T) (hZ : 0 ≤ Z)
    (hzero : Z ≤ (1 + momentRelativeError) * Z₀)
    (hfirst : (1 - momentRelativeError) * (1 - kernelRelativeError) * T * Z₀ ≤ P)
    (hsecond : Q ≤ P + pairMomentCoefficient * (1 + kernelRelativeError) * T ^ 2 * Z₀ / 145) :
    145 * Z * Q / P ^ 2 ≤ groupMomentRatioBound := by
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hu : 0 < 1 - momentRelativeError := by norm_num [momentRelativeError]
  have heta : 0 < 1 - kernelRelativeError := by norm_num [kernelRelativeError]
  have hlow : 0 < (1 - momentRelativeError) * (1 - kernelRelativeError) * T * Z₀ :=
    mul_pos (mul_pos (mul_pos hu heta) hTpos) hZ₀
  have hE : 0 ≤ pairMomentCoefficient * (1 + kernelRelativeError) * T ^ 2 * Z₀ / 145 := by
    have hc : 0 ≤ pairMomentCoefficient := by norm_num [pairMomentCoefficient, momentRelativeError]
    have he : 0 ≤ 1 + kernelRelativeError := by norm_num [kernelRelativeError]
    positivity
  have hbase := normalized_moment_ratio_le 145 Z P Q ((1 + momentRelativeError) * Z₀)
    ((1 - momentRelativeError) * (1 - kernelRelativeError) * T * Z₀)
    (pairMomentCoefficient * (1 + kernelRelativeError) * T ^ 2 * Z₀ / 145)
    (by norm_num) hZ hzero hlow hfirst hE hsecond
  calc
    145 * Z * Q / P ^ 2 ≤ _ := hbase
    _ = 145 * (1 + momentRelativeError) /
          (T * (1 - momentRelativeError) * (1 - kernelRelativeError)) +
        pairMomentCoefficient * ((1 + momentRelativeError) * (1 + kernelRelativeError)) /
          ((1 - momentRelativeError) ^ 2 * (1 - kernelRelativeError) ^ 2) := by
      field_simp
    _ ≤ groupMomentRatioBound := by
      unfold groupMomentRatioBound
      apply add_le_add _ le_rfl
      apply div_le_div_of_nonneg_left
      · norm_num [momentRelativeError]
      · positivity
      · gcongr

/-- The normalized aggregate moment bound in the source yields forty occupied groups. -/
theorem exists_forty_hit_groups_of_ratio {α : Type*}
    (t : Finset α) (w : α → ℝ) (X : α → Fin 145 → ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n) (hX : ∀ n ∈ t, ∀ g, 0 ≤ X n g)
    (hfirst : 0 < groupFirstMoment t w X)
    (hratio : 145 * (∑ n ∈ t, w n) * groupSecondMoment t w X /
      groupFirstMoment t w X ^ 2 ≤ groupMomentRatioBound) :
    ∃ n ∈ t, 40 ≤ (hitGroups (X n)).card := by
  apply exists_many_hit_groups_of_moments t w X 39 hw hX
  have h := (div_lt_iff₀ (sq_pos_of_pos hfirst)).mp (hratio.trans_lt groupMomentRatioBound_lt)
  norm_num only [Nat.cast_ofNat]
  nlinarith

/-- The three finite moment estimates with the stated error budgets force forty hits. -/
theorem exists_forty_hit_groups_of_raw_moments {α : Type*}
    (t : Finset α) (w : α → ℝ) (X : α → Fin 145 → ℝ) (Z₀ T : ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n) (hX : ∀ n ∈ t, ∀ g, 0 ≤ X n g)
    (hZ₀ : 0 < Z₀) (hT : 200000 ≤ T)
    (hzero : (∑ n ∈ t, w n) ≤ (1 + momentRelativeError) * Z₀)
    (hfirst : (1 - momentRelativeError) * (1 - kernelRelativeError) * T * Z₀ ≤
      groupFirstMoment t w X)
    (hsecond : groupSecondMoment t w X ≤ groupFirstMoment t w X +
      pairMomentCoefficient * (1 + kernelRelativeError) * T ^ 2 * Z₀ / 145) :
    ∃ n ∈ t, 40 ≤ (hitGroups (X n)).card := by
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hu : 0 < 1 - momentRelativeError := by norm_num [momentRelativeError]
  have heta : 0 < 1 - kernelRelativeError := by norm_num [kernelRelativeError]
  have hfirstpos : 0 < groupFirstMoment t w X :=
    (mul_pos (mul_pos (mul_pos hu heta) hTpos) hZ₀).trans_le hfirst
  exact exists_forty_hit_groups_of_ratio t w X hw hX hfirstpos
    (groupMomentRatio_le_of_raw_moments _ _ _ Z₀ T hZ₀ hT
      (Finset.sum_nonneg hw) hzero hfirst hsecond)

/-- Forty of the 145 group centers contain a pair whose positive difference is in `[39,106]`. -/
theorem exists_good_group_pair (s : Finset (Fin 145)) (hs : 40 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, 39 ≤ j.val - i.val ∧ j.val - i.val ≤ 106 := by
  classical
  by_contra h
  have hcard : (s.image Fin.val).card ≤ 39 := by
    apply card_le_of_avoids_differences (s.image Fin.val) 39 106 144
    · norm_num
    · norm_num
    · norm_num
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.le_of_lt_succ i.isLt
    · intro x hx y hy hlo hhi
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact h ⟨i, hi, j, hj, hlo, hhi⟩
  have himage : (s.image Fin.val).card = s.card :=
    Finset.card_image_of_injective s Fin.val_injective
  omega


/-- The moment estimate directly produces a good pair of occupied centers. -/
theorem exists_good_group_pair_of_ratio {α : Type*}
    (t : Finset α) (w : α → ℝ) (X : α → Fin 145 → ℝ)
    (hw : ∀ n ∈ t, 0 ≤ w n) (hX : ∀ n ∈ t, ∀ g, 0 ≤ X n g)
    (hfirst : 0 < groupFirstMoment t w X)
    (hratio : 145 * (∑ n ∈ t, w n) * groupSecondMoment t w X /
      groupFirstMoment t w X ^ 2 ≤ groupMomentRatioBound) :
    ∃ n ∈ t, ∃ i : Fin 145, ∃ j : Fin 145,
      0 < X n i ∧ 0 < X n j ∧ 39 ≤ j.val - i.val ∧ j.val - i.val ≤ 106 := by
  obtain ⟨n, hn, hcard⟩ := exists_forty_hit_groups_of_ratio t w X hw hX hfirst hratio
  obtain ⟨i, hi, j, hj, hlo, hhi⟩ := exists_good_group_pair (hitGroups (X n)) hcard
  exact ⟨n, hn, i, j, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, hlo, hhi⟩

end

end Erdos287.ClassicalDI.Moments145
