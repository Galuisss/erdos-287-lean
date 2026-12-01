import Erdos287.KuznetsovRadial.SameSignOrdinaryTrace
import Erdos287.BesselTransform.ConcreteTest
import Erdos287.SinglePrimeMoment.TotientSeries

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.MaassPoincare Erdos287.HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma truncated_divisor_half_sum {N : ℕ} (S : Finset (Modulus N)) {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hcut : ∀ q ∈ S, (q.val : ℝ) ≤ A) :
    (∑ q ∈ S, (q.val.divisors.card : ℝ) * (q.val : ℝ)^(-(1/2 : ℝ))) ≤
      A^(1/2+ε) * (2+ε⁻¹)^2 := by
  let f : ℕ → ℝ := fun q => (q.divisors.card : ℝ) * (q : ℝ)^(-1-ε)
  have hs : Summable f := SinglePrimeMoment.divisor_rpow_summable hε
  have hsn := hs.comp_injective (Subtype.val_injective (p:=fun q : ℕ => 0 < q ∧ N∣q))
  have hterm (q : Modulus N) (hq : q ∈ S) :
      (q.val.divisors.card : ℝ)*(q.val : ℝ)^(-(1/2 : ℝ)) ≤ A^(1/2+ε)*f q.val := by
    have hq0 : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1
    have he : (q.val : ℝ)^(-(1/2 : ℝ)) =
        (q.val : ℝ)^(1/2+ε)*(q.val : ℝ)^(-1-ε) := by
      rw [← Real.rpow_add hq0]
      congr 1
      ring
    rw [he]
    have hp := Real.rpow_le_rpow hq0.le (hcut q hq) (show 0 ≤ 1/2+ε by linarith)
    simpa only [f, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
        (Real.rpow_nonneg hq0.le (-1-ε))
  calc
    _ ≤ ∑ q ∈ S, A^(1/2+ε)*f q.val := Finset.sum_le_sum hterm
    _ = A^(1/2+ε)*∑ q ∈ S, f q.val := (Finset.mul_sum _ _ _).symm
    _ ≤ A^(1/2+ε)*∑' q : Modulus N, f q.val :=
      mul_le_mul_of_nonneg_left (hsn.sum_le_tsum S (fun _ _ => by dsimp [f]; positivity)) (by positivity)
    _ ≤ A^(1/2+ε)*∑' q : ℕ, f q := mul_le_mul_of_nonneg_left
      (tsum_comp_le_tsum_of_inj hs (fun _ => by dsimp [f]; positivity) Subtype.val_injective)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (SinglePrimeMoment.divisor_rpow_tsum_bound hε) (by positivity)

lemma ordinary_geometric_power_bound {N : ℕ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Y : ℝ} (hY : 1 ≤ Y) (g : LogTest Y) {B ε : ℝ} (hB : 0 ≤ B)
    (hg : ∀ t, ‖g.profile t‖≤B) (hε : 0 < ε) :
    ‖ordinaryPhysicalGeometricSum (n:=(n : ℤ)) (m:=(m : ℤ)) N
      (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le hY)) g.physical‖ ≤
      B * Real.sqrt m *
        ((4*Real.pi*Real.sqrt ((n : ℝ)*m)*Real.exp 10)*Y)^(1/2+ε) * (2+ε⁻¹)^2 := by
  let X : ℝ := 4*Real.pi*Real.sqrt ((n : ℝ)*m)
  have hX : 0 < X := by dsimp [X]; positivity
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  let hn0 : (n : ℤ)≠0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ)≠0 := by exact_mod_cast hm.ne'
  let hl := div_pos (Real.exp_pos (-10)) hY0
  let S := ordinaryPhysicalModuli N hn0 hm0 hl
  have hcut (q : Modulus N) (hq : q∈S) : (q.val : ℝ) ≤ (X*Real.exp 10)*Y := by
    have h := (mem_ordinaryPhysicalModuli_iff hn0 hm0 hl q).mp hq
    change Real.exp (-10)/Y ≤ ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q at h
    have he : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q = X/q.val := by
      simp only [ordinaryPhysicalArgument, Int.natAbs_natCast, X]
    rw [he] at h
    have hq0 : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1
    have hc := (div_le_div_iff₀ hY0 hq0).mp h
    have he10 : Real.exp (-10)*Real.exp 10=1 := by rw [← Real.exp_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hc (Real.exp_pos 10).le]
  have hterm (q : Modulus N) (hq : q∈S) :
      ‖star (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
        ((1/(q.val : ℝ) : ℝ) • g.physical (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q))‖ ≤
      B*Real.sqrt m*((q.val.divisors.card : ℝ)*(q.val : ℝ)^(-(1/2 : ℝ))) := by
    have hq0 : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1
    have harg := ordinaryPhysicalArgument_pos hn0 hm0 q
    have hp : ‖g.physical (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q)‖≤B := by
      simpa only [LogTest.physical, if_pos harg] using hg (Real.log (ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q))
    have hK := norm_kloostermanSum_le_seed q.val n m hm
    rw [kloostermanSum_eq_project] at hK
    simp only [Int.cast_natCast] at hK
    rw [norm_mul, norm_star, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hq0)]
    apply (mul_le_mul hK (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity) (by positivity)).trans_eq
    have he : Real.sqrt q.val/(q.val : ℝ) = (q.val : ℝ)^(-(1/2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      calc
        (q.val : ℝ)^(1/2 : ℝ)/(q.val : ℝ) = (q.val : ℝ)^(1/2 : ℝ)/(q.val : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
        _ = (q.val : ℝ)^((1/2 : ℝ)-1) := (Real.rpow_sub hq0 _ _).symm
        _ = _ := by norm_num
    calc
      _ = B*Real.sqrt m*((q.val.divisors.card : ℝ)*(Real.sqrt q.val/(q.val : ℝ))) := by ring
      _ = _ := by rw [he]
  unfold ordinaryPhysicalGeometricSum
  simp only [Int.cast_natCast]
  calc
    _ ≤ ∑ q ∈ S, B*Real.sqrt m*((q.val.divisors.card : ℝ)*(q.val : ℝ)^(-(1/2 : ℝ))) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (B*Real.sqrt m)*∑ q ∈ S, (q.val.divisors.card : ℝ)*(q.val : ℝ)^(-(1/2 : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (B*Real.sqrt m)*(((X*Real.exp 10)*Y)^(1/2+ε)*(2+ε⁻¹)^2) :=
      mul_le_mul_of_nonneg_left (truncated_divisor_half_sum S (by positivity) hε hcut) (by positivity)
    _ = _ := by dsimp only [X]; ring

end
end Erdos287.ClassicalDI.Selberg
