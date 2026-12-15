import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitDeterminant
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicTensor

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensor

open_ipra exports

set_option autoImplicit false

variable {k : ℕ}

/-- Produce all modular products and the selected determinant from
one monic coefficient word and the raw source word in its basis. -/
def selectedRawDeterminantFromMonic (q d F S v W : PTm k) : PTm k :=
  HeckeColengthResidueUnitDeterminant.selectedRawDeterminantFromTensor q d (monicProductWord q d F) S v W

ipra_subst selectedRawDeterminantFromMonic
  [HeckeColengthResidueUnitDeterminant.subst_selectedRawDeterminantFromTensor, subst_monicProductWord]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensor
