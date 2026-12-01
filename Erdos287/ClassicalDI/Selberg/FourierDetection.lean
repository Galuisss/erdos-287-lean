import Erdos287.SpectralGap.Residual.NonzeroFourier
import Erdos287.SpectralProbe.SubbandNative
import Erdos287.SpectralGap.FullBand.SpectralAction
import Erdos287.KuznetsovRadial.MixedSingletonLimits

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe SpectralResolution PoincareBound
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

lemma singleProbe_scaledCombination {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n≠0) :
    let I : Finset ℤ := {n}
    let hI : ∀ m∈I,m≠0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
    let hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
    let hbound : ∀ m∈I,(m.natAbs : ℝ)≤2*(n.natAbs : ℝ) := fun m hm => by
      rw [Finset.mem_singleton.mp hm]
      linarith [show (0 : ℝ) ≤ (n.natAbs : ℝ) from Nat.cast_nonneg _]
    scaledCombinationL2 hN I (fun _=>1) (scaledProbe (1/100)) (scaledProbe_continuous _)
      (by norm_num : (0 : ℝ)<1/100) hP (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs)
      hI hbound = singleVector hN n hn := by
  classical
  dsimp only
  let I : Finset ℤ := {n}
  have hI : ∀ m∈I,m≠0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hbound : ∀ m∈I,(m.natAbs : ℝ)≤2*(n.natAbs : ℝ) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith [show (0 : ℝ) ≤ (n.natAbs : ℝ) from Nat.cast_nonneg _]
  have heq := combinationL2_eq_sum hN I (fun _=>1) (scaledProfile (scaledProbe (1/100)))
    (fun _ _ => sqrtProfile_continuous (scaledProbe_continuous _) _)
    (div_pos (by norm_num : (0 : ℝ)<1/100) (mul_pos (by norm_num : (0 : ℝ)<2) hP))
    (scaledProfile_heightSupport I (by norm_num : (0 : ℝ)<1/100) hP
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs) hI hbound)
  change scaledCombinationL2 hN I (fun _=>1) (scaledProbe (1/100)) (scaledProbe_continuous _)
    (by norm_num : (0 : ℝ)<1/100) hP
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs) hI hbound = _ at heq
  rw [heq]
  let i : I := ⟨n,Finset.mem_singleton_self n⟩
  have hi (j : I) : j=i := Subtype.ext (Finset.mem_singleton.mp j.property)
  rw [Fintype.sum_eq_single i (fun j hj => False.elim (hj (hi j)))]
  simp only [one_smul]
  rfl

lemma singleVector_badBand_projection_zero_of_radial {N : ℕ} (hN : 0 < N)
    (n : ℤ) (hn : n≠0)
    (hzero : surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN (3/16) n hn)=0) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo (singleVector hN n hn)=0 := by
  classical
  let I : Finset ℤ := {n}
  have hI : ∀ m∈I,m≠0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hbound : ∀ m∈I,(m.natAbs : ℝ)≤2*(n.natAbs : ℝ) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith [show (0 : ℝ) ≤ (n.natAbs : ℝ) from Nat.cast_nonneg _]
  have hh := subband_project_scaledCombination_eq_native_calculus hN (3/16) (Ioo 0 (3/16))
    measurableSet_Ioo (fun _ he => ⟨he.1.le,he.2.le⟩) I (fun _=>1)
    (scaledProbe (1/100)) (scaledProbe_continuous _) hP (by norm_num : (0 : ℝ)<1/100)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs) hI hbound
  rw [bandCoefficientVector_singleton hN (3/16) n hn hI,hzero,map_zero] at hh
  rw [singleProbe_scaledCombination hN n hn] at hh
  exact hh.symm

lemma bad_eigengraph_eq_zero_of_radial {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam : lam∈Ioo (0 : ℝ) (3/16)) (u : Lp ℂ 2 (quotientArea N))
    (hg : (u,(lam : ℂ) • u)∈(surfaceLaplacian hN).graph)
    (hzero : ∀ n (hn : n≠0), surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN (3/16) n hn)=0) : u=0 := by
  by_contra hu
  let r := Real.sqrt (1/4-lam)
  have hlamlo := hlam.1
  have hlamhi := hlam.2
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrsq : r^2=1/4-lam := Real.sq_sqrt (by linarith)
  have hrhalf : r < 1/2 := by nlinarith [Real.sqrt_nonneg (1/4-lam)]
  let v : (surfaceLaplacian hN).domain := ⟨u,LinearPMap.mem_domain_of_mem_graph hg⟩
  have heig : surfaceLaplacian hN v = ((1/4-r^2 : ℝ) : ℂ) • v.val := by
    rw [show 1/4-r^2=lam by linarith]
    exact ((LinearPMap.image_iff v.property).mpr hg).symm
  obtain ⟨n,hn,hcoeff⟩ := SpectralGap.Residual.exists_nonzero_fullCoefficient_of_positive hN v hr hrhalf heig hu
  have hprobe := singleVector_badBand_projection_zero_of_radial hN n hn (hzero n hn)
  have hfix := SpectralGap.FullBand.projection_eigengraph hN hlam.1.le u hg (Ioo 0 (3/16)) measurableSet_Ioo
  rw [ite_eq_left hlam] at hfix
  have hsym := (surfaceSpectralProjection_isStarProjection hN (Ioo 0 (3/16)) measurableSet_Ioo).isSelfAdjoint.isSymmetric u (singleVector hN n hn)
  change inner ℂ (surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo u)
    (singleVector hN n hn) = inner ℂ u
      (surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo (singleVector hN n hn)) at hsym
  rw [hfix,hprobe,inner_zero_right] at hsym
  apply hcoeff
  change exceptionalCoefficient hN u r n=0
  simp only [exceptionalCoefficient,dite_eq_right hn,hsym,map_zero,zero_div]

end
end Erdos287.ClassicalDI.Selberg
