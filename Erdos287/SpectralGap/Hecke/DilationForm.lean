module

public import Erdos287.SpectralGap.Hecke.LevelForm
public import Erdos287.MaassPoincare.CuspTransport.Form

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspNormalizer

noncomputable section

set_option backward.isDefEq.respectTransparency false

def normalizerFormUnitary {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hb : 0 < b)
    (hL : a * b = L) (hLp : 0 < L) : SurfaceFormDomain hLp ≃ₗᵢ[ℂ] SurfaceFormDomain hLp := by
  subst L
  exact CuspTransport.formUnitary w ha hb

lemma normalizerFormUnitary_value {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hb : 0 < b)
    (hL : a * b = L) (hLp : 0 < L) (v : SurfaceFormDomain hLp) :
    (surfaceEnergyEmbedding hLp).j (normalizerFormUnitary w ha hb hL hLp v) =
      normalizerUnitary w ha hL ((surfaceEnergyEmbedding hLp).j v) := by
  subst L
  exact CuspTransport.formUnitary_value w ha hb v

def frickeFormUnitary {N : ℕ} (hN : 0 < N) : SurfaceFormDomain hN ≃ₗᵢ[ℂ] SurfaceFormDomain hN :=
  normalizerFormUnitary (frickeData N) hN zero_lt_one (Nat.mul_one N) hN

def inverseFrickeFormUnitary {N : ℕ} (hN : 0 < N) : SurfaceFormDomain hN ≃ₗᵢ[ℂ] SurfaceFormDomain hN :=
  normalizerFormUnitary (frickeData N).inverse hN zero_lt_one (Nat.mul_one N) hN

lemma frickeFormUnitary_value {N : ℕ} (hN : 0 < N) (v : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding hN).j (frickeFormUnitary hN v) =
      frickeUnitary hN ((surfaceEnergyEmbedding hN).j v) :=
  normalizerFormUnitary_value (frickeData N) hN zero_lt_one (Nat.mul_one N) hN v

lemma inverseFrickeFormUnitary_value {N : ℕ} (hN : 0 < N) (v : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding hN).j (inverseFrickeFormUnitary hN v) =
      inverseFrickeUnitary hN ((surfaceEnergyEmbedding hN).j v) :=
  normalizerFormUnitary_value (frickeData N).inverse hN zero_lt_one (Nat.mul_one N) hN v

/-- The actual dilation degeneracy pullback on the original completed Dirichlet form domains. -/
def dilationFormPullback {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    SurfaceFormDomain hN →L[ℂ] SurfaceFormDomain (Nat.mul_pos hN hp) :=
  (frickeFormUnitary (Nat.mul_pos hN hp)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((levelFormPullback hN (Nat.mul_pos hN hp) (dvd_mul_right N p)).comp
      (inverseFrickeFormUnitary hN).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The original value inclusions intertwine the genuine completed-form dilation map with the
actual native surface `L²` pullback. -/
theorem dilationFormPullback_value {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (v : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding (Nat.mul_pos hN hp)).j (dilationFormPullback hN hp v) =
      dilationPullback hN hp ((surfaceEnergyEmbedding hN).j v) := by
  change (surfaceEnergyEmbedding (Nat.mul_pos hN hp)).j
    (frickeFormUnitary (Nat.mul_pos hN hp)
      (levelFormPullback hN (Nat.mul_pos hN hp) (dvd_mul_right N p) (inverseFrickeFormUnitary hN v))) = _
  rw [frickeFormUnitary_value, levelFormPullback_value, inverseFrickeFormUnitary_value]
  rfl

end

end Erdos287.SpectralGap.Hecke
