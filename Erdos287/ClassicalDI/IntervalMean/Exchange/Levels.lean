import Erdos287.ClassicalDI.IntervalMean.Twist
import Erdos287.ClassicalDI.IntervalMean.SourceLevelExchange
import Erdos287.ClassicalDI.IntervalMean.Constants
import Mathlib.Algebra.Order.Archimedean.Basic

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set SpectralProbe
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def exchangeIntervalSup (C Y P : ℝ) (hY : 0 < Y) : ℝ :=
  Finset.univ.sup' (by exact ⟨(0 : Fin 18),Finset.mem_univ _⟩)
    (fun i : Fin 18 => intervalSup ((2 : ℝ)^i.val*C) Y P hY)

lemma intervalSup_le_exchangeIntervalSup (C Y P : ℝ) (hY : 0 < Y) (i : Fin 18) :
    intervalSup ((2 : ℝ)^i.val*C) Y P hY ≤ exchangeIntervalSup C Y P hY :=
  Finset.le_sup' (fun i : Fin 18 => intervalSup ((2 : ℝ)^i.val*C) Y P hY) (Finset.mem_univ i)

lemma exchangeIntervalSup_nonneg (C Y P : ℝ) (hY : 0 < Y) :
    0 ≤ exchangeIntervalSup C Y P hY :=
  (intervalSup_nonneg C Y P hY).trans (by simpa using intervalSup_le_exchangeIntervalSup C Y P hY (0 : Fin 18))

def positiveWindow (L : ℝ) : Finset ℕ+ :=
  (positiveLevelRange ⌊2*L⌋₊).filter (fun c => L≤(c : ℝ) ∧ (c : ℝ)<2*L)

lemma mem_positiveWindow (L : ℝ) (c : ℕ+) :
    c∈positiveWindow L ↔ L≤(c : ℝ) ∧ (c : ℝ)<2*L := by
  simp only [positiveWindow,Finset.mem_filter]
  constructor
  · exact And.right
  · intro hc
    exact ⟨(mem_positiveLevelRange_floor _ _).mpr hc.2.le,hc⟩

lemma exchange_level_dyadic_cover {C : ℝ} (hC : 0 < C) (c : ℕ+)
    (hc : C≤(c : ℝ) ∧ (c : ℝ)≤100000*C) :
    ∃ i : Fin 18, c∈positiveWindow ((2 : ℝ)^i.val*C) := by
  have hratio : 1≤(c : ℝ)/C := (le_div_iff₀ hC).mpr (by simpa using hc.1)
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ)<2)
  have hipow : (2 : ℝ)^i ≤ 100000 := hi.trans ((div_le_iff₀ hC).mpr hc.2)
  have hi18 : i<18 := by
    by_contra hh
    have hp : (2 : ℝ)^18 ≤ (2 : ℝ)^i := pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (by omega)
    norm_num at hp hipow ⊢
    linarith
  refine ⟨⟨i,hi18⟩,(mem_positiveWindow _ _).mpr ⟨?_,?_⟩⟩
  · exact (le_div_iff₀ hC).mp hi
  · have hh := (div_lt_iff₀ hC).mp hi'
    rw [pow_succ] at hh
    convert hh using 1 <;> ring

lemma sum_positiveWindow_eq_mean {Y : ℝ} (L : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n∈I,n≠0) :
    (∑ c∈positiveWindow L, surfaceMass c.pos Y I a hn0)=mean L Y I a hn0 := by
  let emb : levelWindow L ↪ ℕ+ :=
    ⟨fun N => ⟨N.val,levelWindow_pos N.property⟩,fun a b h => Subtype.ext (congrArg PNat.val h)⟩
  have he : (levelWindow L).attach.map emb=positiveWindow L := by
    ext c
    constructor
    · intro hc
      obtain ⟨N,hN,rfl⟩ := Finset.mem_map.mp hc
      exact (mem_positiveWindow _ _).mpr ⟨levelWindow_lower N.property,levelWindow_upper N.property⟩
    · intro hc
      have hh := (mem_positiveWindow _ _).mp hc
      have hnat : c.val∈levelWindow L := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.pos,(Nat.le_floor_iff (by linarith : 0≤2*L)).mpr hh.2.le⟩,hh⟩
      exact Finset.mem_map.mpr ⟨⟨c.val,hnat⟩,Finset.mem_attach _ _,rfl⟩
  rw [← he,Finset.sum_map]
  rfl

end
end Erdos287.ClassicalDI.IntervalMean

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set SpectralProbe
open scoped Classical
set_option backward.isDefEq.respectTransparency false

lemma sum_sourceExchangeLevels_le_dyadic {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    (F : ℕ+ → ℝ) (hF : ∀ c,0≤F c) :
    (∑ c∈sourceExchangeLevels L P Y,F c) ≤
      ∑ i : Fin 18, ∑ c∈positiveWindow ((2 : ℝ)^i.val*(P*Y/L)),F c := by
  have hC : 0 < P*Y/L := by positivity
  have hpoint (c : ℕ+) (hc : c∈sourceExchangeLevels L P Y) :
      F c ≤ ∑ i : Fin 18, if c∈positiveWindow ((2 : ℝ)^i.val*(P*Y/L)) then F c else 0 := by
    have hh := (mem_sourceExchangeLevels L P Y c).mp hc
    obtain ⟨i,hi⟩ := exchange_level_dyadic_cover hC c ⟨hh.1.le,hh.2⟩
    have h := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun j : Fin 18 => if c∈positiveWindow ((2 : ℝ)^j.val*(P*Y/L)) then F c else 0)
      (fun j _ => by split_ifs <;> simp only [hF c,le_refl]) (Finset.mem_univ i)
    simpa only [ite_eq_left hi] using h
  calc
    _ ≤ ∑ c∈sourceExchangeLevels L P Y,
        ∑ i : Fin 18, if c∈positiveWindow ((2 : ℝ)^i.val*(P*Y/L)) then F c else 0 :=
      Finset.sum_le_sum hpoint
    _ = ∑ i : Fin 18, ∑ c∈sourceExchangeLevels L P Y,
        if c∈positiveWindow ((2 : ℝ)^i.val*(P*Y/L)) then F c else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun c hc => (Finset.mem_filter.mp hc).2) (fun c _ _ => hF c)

lemma sum_sourceExchangeLevels_twist_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (t : ℝ)
    (hn0 : ∀ n∈I,n≠0) :
    (∑ c∈sourceExchangeLevels L P Y, surfaceMass c.pos Y I (spectralTwist (fun _=>1) t) hn0) ≤
      18*(1+|t| *Real.log 2)^2*exchangeIntervalSup (P*Y/L) Y P hY := by
  have hh := sum_sourceExchangeLevels_le_dyadic hL hP hY
    (fun c => surfaceMass c.pos Y I (spectralTwist (fun _=>1) t) hn0)
    (fun c => surfaceMass_nonneg c.pos hY.le I _ hn0)
  calc
    _ ≤ ∑ i : Fin 18, mean ((2 : ℝ)^i.val*(P*Y/L)) Y I (spectralTwist (fun _=>1) t) hn0 := by
      simpa only [sum_positiveWindow_eq_mean] using hh
    _ ≤ ∑ i : Fin 18, (1+|t| *Real.log 2)^2*intervalSup ((2 : ℝ)^i.val*(P*Y/L)) Y P hY :=
      Finset.sum_le_sum (fun i _ => interval_twist_bound _ _ hY hP hI hIP t hn0)
    _ ≤ ∑ _i : Fin 18, (1+|t| *Real.log 2)^2*exchangeIntervalSup (P*Y/L) Y P hY :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (intervalSup_le_exchangeIntervalSup _ _ _ hY i) (sq_nonneg _))
    _ = _ := by simp; ring

end
end Erdos287.ClassicalDI.IntervalMean

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
lemma exchangeIntervalSup_le (C Y P B : ℝ) (hY : 0 < Y)
    (h : ∀ i : Fin 18, intervalSup ((2 : ℝ)^i.val*C) Y P hY≤B) :
    exchangeIntervalSup C Y P hY≤B := by
  exact Finset.sup'_le _ _ (fun i _ => h i)
end
end Erdos287.ClassicalDI.IntervalMean
