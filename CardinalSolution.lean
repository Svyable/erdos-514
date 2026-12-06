module

public import Erdos514.CardinalStatement
public import Erdos514.SmallMenu

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.CardinalPublication

theorem radial_envelope : RadialEnvelopeStatement :=
  SectorSpikes.haymanEnvelope

theorem exact_cardinal_threshold : CardinalEqualityStatement :=
  SectorSpikes.exact_threshold_unconditional

theorem small_menu_exact_liminf : SmallMenuStatement := by
  intro ι F hF hsmall
  obtain ⟨f, hf, ht, hM, hsmall'⟩ := SmallMenu.small_menu_liminf F hF hsmall
  refine ⟨f, hf, ht, hM, ?_⟩
  intro i γ hγ
  exact Liminf.ratio_liminf_eq_zero (fun _ => norm_nonneg _)
    ((hF i).comp (hM.comp hγ.2)) (hsmall' i γ hγ)

theorem cardinal_bounds : CardinalBoundsStatement :=
  ⟨SmallMenu.aleph0_lt_universalNumber, SmallMenu.universalNumber_le_continuum⟩

end Erdos514.CardinalPublication
