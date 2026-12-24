import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitGrid
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitTranslation
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridCoarse

/-! # Selected counts on the zero residue class

The zero class of the finer grid consists of dilates of the coarse
columns. Scaling the center and threshold accordingly preserves each
bit, including the exclusion of the zero vector. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalAffineDeterminant (integer_translate)
open RationalDigitColumns (refined_zero)
open RationalImageTransport (integer_scale)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg)

theorem orbit_at_zero {M : PRAModel} {x : M.V} {E e d Z L q : PTm 1} (D C t : PTm 1)
    (alg : isRatAlg E e d ∈ theory M x) (basis : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hZ : integerRect Z d one ∈ theory M x)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x) :
    ResidueGrid.atZero M x
      (orbitGrid E e d D C (pw q d * t) (scaleMat (natCode q) Z d one) (L*q))
      (orbitGrid E e d D C t Z L) L q d := by
  intro w _
  rw [orbitGrid_at,orbitGrid_at]
  ipra_derive [alg,basis,ie,hZ,hL,hq]
  have ix := integer_translate (RationalDigitColumns.integer d L w) hZ
  have iy := integer_translate (RationalDigitColumns.integer d (L*q) (WordZip.join L q d w zero))
    (integer_scale q hZ)
  exact orbitBit_dilation D C t alg basis ie ix iy hq (refined_zero Z d w hL hq)

#print axioms orbit_at_zero

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
