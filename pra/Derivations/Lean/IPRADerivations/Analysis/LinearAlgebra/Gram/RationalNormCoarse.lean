import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridCoarse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormGrid
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitTranslation
import IPRADerivations.Foundations.PositiveScaleComparison

/-! # Homogeneity of the norm test on the zero grid

Joining an all-zero offset and scaling the center by q dilates
the translated column by q. The absolute determinant and the
cutoff then acquire the same positive factor. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerBasis)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open NaturalMinimum (choose_scale)
open RationalIntegralRepresentation (norm_scale)
open RationalDigitColumns (refined_zero)

theorem norm_at_zero {M : PRAModel} {x : M.V} {E C d L q : PTm 1} (t : PTm 1)
    (basis : integerBasis E d ∈ theory M x) (hC : integerRect C d one ∈ theory M x)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x) :
    ResidueGrid.atZero M x (gridTest E (scaleMat (natCode q) C d one) (L*q) d (pw q d*t))
      (gridTest E C L d t) L q d := by
  intro w _
  rw [gridTest_at,gridTest_at]
  ipra_derive [basis,hC,hL,hq]
  have iy := integer_translate (RationalDigitColumns.integer d L w) hC
  have eq := norm_scale basis iy (refined_zero C d w hL hq)
  exact (Common.congrEqb (congrMonus eq (.eqRefl _)) (.eqRefl _)).eqTrans
    (choose_scale _ _ (pw_one_le hq d))

#print axioms norm_at_zero

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
