module

public import Erdos287.SpectralGap.Hecke.NormalizerCusp
public import Erdos287.MaassPoincare.CuspTransport.Spectral

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Native real-normalizer transport of the original unbounded surface eigengraph, allowing
the concrete product level to be written in its original arithmetic order. -/
lemma normalizerUnitary_eigengraph {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hb : 0 < b)
    (hL : a * b = L) (hLp : 0 < L) (u : Lp ℂ 2 (quotientArea L)) (lam : ℂ)
    (hu : (u, lam • u) ∈ (surfaceLaplacian hLp).graph) :
    (normalizerUnitary w ha hL u, lam • normalizerUnitary w ha hL u) ∈ (surfaceLaplacian hLp).graph := by
  subst L
  have hd := LinearPMap.mem_domain_of_mem_graph hu
  have he := ((LinearPMap.image_iff hd).mpr hu).symm
  have ht := CuspTransport.surfaceEigenvector_unitary w ha hb ⟨u, hd⟩ lam he
  apply (LinearPMap.image_iff (CuspTransport.domainUnitary w ha hb ⟨u, hd⟩).property).mp
  exact ht.symm

end

end Erdos287.SpectralGap.Hecke
