import Erdos287.ClassicalDI.Selberg.TraceLower
import Erdos287.ClassicalDI.Selberg.Geometric
import Erdos287.ClassicalDI.Selberg.PowerComparison
import Erdos287.ClassicalDI.Selberg.Projection

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma source_profile_norm_le (Y : ℝ) (hY : 1 ≤ Y) (u : ℝ) :
    ‖(sourceLogTest Y hY).profile u‖ ≤ 68 := by
  simpa only [sourceLogTest,Complex.norm_real,Real.norm_eq_abs,iteratedDeriv_zero,Nat.zero_add,pow_one] using
    BesselOrder.logDensity_derivative_bound 0 (by omega) (u+Real.log (1000*Y))

lemma source_atom_geometric_lower {N : ℕ} [NeZero N] (hN : 0 < N)
    {Y lam c r : ℝ} (hY : 1 ≤ Y) {n : ℕ} (hn : 0 < n) (hlam : lam∈Ioo (0 : ℝ) (3/16))
    (hpacket : ∀ i : BadIndex hN, 0 < badEigenvalue hN i →
      0 ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) (badEigenvalue hN i)).re)
    (hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re) :
    c*Y^(2*r)*(surfaceSpectralMeasure hN (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))).real {lam} ≤
      ‖ordinaryPhysicalGeometricSum (n:=(n : ℤ)) (m:=(n : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')
        (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) (sourceLogTest Y hY).physical‖ +
      Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) +
        400*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) := by
  let g := sourceLogTest Y hY
  let R := Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget g*(1+(n : ℝ)/N)
  let H := 400*derivativeBudget g*(1+(n : ℝ)/N)
  let G := ordinaryPhysicalGeometricSum (n:=(n : ℤ)) (m:=(n : ℤ)) N
    (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')
    (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical
  have ht := (native_sameSign_ordinary_trace hN hn hn g hY)
  have hlim : Tendsto (fun j : ℕ =>
      (neumannHolomorphicSpectrum g N n n-sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n n hn hn).re+R+H)
      atTop (𝓝 (G.re+R+H)) :=
    (((Complex.continuous_re.tendsto _).comp ht).add_const R).add_const H
  have hlimBound : c*Y^(2*r)*(surfaceSpectralMeasure hN
      (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))).real {lam} ≤ G.re+R+H := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have ha := source_atom_quadratic_lower hN (by linarith : (1/4 : ℝ) ≤ j) hY hn hlam hpacket hlower
    rw [radial_atom_mass_nested hN (by linarith : (3/16 : ℝ) ≤ j)
      ⟨hlam.1.le,hlam.2.le⟩ (n : ℤ) (by exact_mod_cast hn.ne')] at ha
    have hH := (neg_le_abs (neumannHolomorphicSpectrum g N n n).re).trans
      ((Complex.abs_re_le_norm _).trans (native_holomorphic_abs_bound g hn))
    simp only [Complex.sub_re]
    change _ ≤ -(sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n n hn hn).re+R at ha
    change -(neumannHolomorphicSpectrum g N n n).re ≤ H at hH
    linarith
  exact hlimBound.trans (by have h := Complex.re_le_norm G; linarith)

lemma source_error_budget {N n : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 1 ≤ Y) :
    Real.exp 301200*(1+Real.log (2*Y))*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) +
      400*derivativeBudget (sourceLogTest Y hY)*(1+(n : ℝ)/N) ≤
      ((Real.exp 301200+400)*10000000000000*(1+(n : ℝ)/N))*(1+Real.log (2*Y)) := by
  let D := derivativeBudget (sourceLogTest Y hY)
  let L := 1+Real.log (2*Y)
  have hD : 0 ≤ D := derivativeBudget_nonneg _
  have hL : 1 ≤ L := by have h := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2*Y); dsimp [L]; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hDb := sourceLogTest_derivativeBudget Y hY
  calc
    _ ≤ Real.exp 301200*L*D*(1+(n : ℝ)/N)+400*L*D*(1+(n : ℝ)/N) := by
      gcongr
      linarith [hL]
    _ = (Real.exp 301200+400)*D*(1+(n : ℝ)/N)*L := by ring
    _ ≤ _ := by gcongr

lemma positive_radial_small_atom_mass_zero {N : ℕ} [NeZero N] (hN : 0 < N)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : lam∈Ioo (0 : ℝ) (3/16)) :
    (surfaceSpectralMeasure hN (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))).real {lam}=0 := by
  let w := (surfaceSpectralMeasure hN (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))).real {lam}
  apply le_antisymm _ measureReal_nonneg
  by_contra hw
  have hwpos : 0 < w := lt_of_not_ge hw
  let r := Real.sqrt (1/4-lam)
  have hlamlo := hlam.1
  have hlamhi := hlam.2
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrsq : r^2=1/4-lam := Real.sq_sqrt (by linarith)
  have hrhalf : r < 1/2 := by nlinarith [Real.sqrt_nonneg (1/4-lam)]
  have hrquarter : 1/4 < r := by nlinarith [Real.sqrt_nonneg (1/4-lam)]
  obtain ⟨c,hc,hcY⟩ := ClassicalDI.Bessel.eventually_source_transform_lower hrpos hrhalf
  let ε := r-1/4
  have hε : 0 < ε := sub_pos.mpr hrquarter
  let A := 4*Real.pi*Real.sqrt ((n : ℝ)*n)*Real.exp 10
  let C := 68*Real.sqrt n*A^(1/2+ε)*(2+ε⁻¹)^2
  let D := (Real.exp 301200+400)*10000000000000*(1+(n : ℝ)/N)
  have hgrowth : ∀ᶠ Y : ℝ in atTop, (c*w)*Y^(2*r) ≤ C*Y^(1/2+ε)+D*(1+Real.log (2*Y)) := by
    filter_upwards [hcY,eventually_badPacket_multiplier_nonnegative hN,eventually_ge_atTop (1 : ℝ)] with Y hcY hpY hY
    have hlower : c*Y^(2*r) ≤ -(sameSignPositiveMultiplier (sourceLogTest Y hY) lam).re := by
      rw [sameSignPositiveMultiplier,ite_eq_right (by linarith : ¬1/4 ≤ lam)]
      exact hcY hY
    have hs := source_atom_geometric_lower hN hY hn hlam (hpY hY) hlower
    have hgeom := ordinary_geometric_power_bound (N:=N) hn hn hY (sourceLogTest Y hY)
      (by norm_num : (0 : ℝ) ≤ 68) (source_profile_norm_le Y hY) hε
    have hA : 0 ≤ A := by dsimp [A]; positivity
    rw [Real.mul_rpow hA (by linarith : 0 ≤ Y)] at hgeom
    have he := source_error_budget (n:=n) hN hY
    change _ ≤ (68*Real.sqrt n)*(A^(1/2+ε)*Y^(1/2+ε))*(2+ε⁻¹)^2 at hgeom
    change _ ≤ D*(1+Real.log (2*Y)) at he
    change c*Y^(2*r)*w ≤ _ at hs
    calc
      (c*w)*Y^(2*r) = c*Y^(2*r)*w := by ring
      _ ≤ _ := hs
      _ ≤ C*Y^(1/2+ε)+D*(1+Real.log (2*Y)) := by
        have hh := add_le_add hgeom he
        dsimp [C]
        linarith
  exact power_log_contradiction (by linarith : 0 < 2*r) (by dsimp [ε]; linarith : 1/2+ε < 2*r)
    (mul_pos hc hwpos) hgrowth

lemma positive_radial_small_atom_projection_zero {N : ℕ} [NeZero N] (hN : 0 < N)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : lam∈Ioo (0 : ℝ) (3/16)) :
    surfaceSpectralProjection hN {lam} (measurableSet_singleton lam)
      (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))=0 := by
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [surfaceSpectralProjection_norm_sq,positive_radial_small_atom_mass_zero hN hn hlam]

lemma positive_radial_badBand_projection_zero {N : ℕ} [NeZero N] (hN : 0 < N)
    {n : ℕ} (hn : 0 < n) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN (3/16) n (by exact_mod_cast hn.ne'))=0 := by
  apply projection_zero_of_atoms hN (by norm_num : (0 : ℝ) ≤ 3/16) (by norm_num : (3/16 : ℝ) < 1/4)
    _ measurableSet_Ioo (fun _ he => ⟨he.1.le,he.2.le⟩)
  intro lam hlam
  exact positive_radial_small_atom_projection_zero hN hn hlam

end
end Erdos287.ClassicalDI.Selberg
