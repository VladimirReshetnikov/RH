import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralLine
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularAffineNorm
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineSumTable

/-! # A signed difference table for the norm along an integral line

Use the determinant expansion of the multiplication matrix on P+iQ.
The zeroth row agrees in absolute value with the norm of any integral
representation of the column at that position. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open AffineDifference (sumTable sum_entry sum_differences)
open RationalAffineDeterminant (coeff orientation regular_weight)
open RationalIntegralBlocks (integerBasis)
open RationalStarAlgebraTraceForm (regRep)
open RowVariation (entry differences)
open RuntimePermutationWords (count)

variable {M : PRAModel} {x : M.V} {X : PTm 2} {P Q d N i j : PTm 1} {E C : PTm 1}

def normTable (E P Q d : PTm 1) : ZT 2 :=
  sumTable (coeff (regRep E d P) d) (coeff (regRep E d Q) d) (orientation d) d (count d)

theorem normTable_differences (M : PRAModel) (x : M.V) (E P Q d N : PTm 1) :
    differences M x (normTable E P Q d) d N :=
  sum_differences M x _ _ _ d (count d) N

theorem IntegralLine.norm_value (line : IntegralLine M x X P Q d N)
    (base : integerBasis E d ∈ theory M x) (hi : le i N ∈ theory M x) :
    (norm E d (inst2 X i (var 0)) ≐ zabs (entry (normTable E P Q d) zero (pairT i (var 0))))
      ∈ theory M x := by
  ipra_derive [base,hp := line.origin,hq := line.direction,eq := line.value i hi]
  unfold normTable
  exact ipra_chain [norm_congr E eq,regular_weight i base hp hq,
    ← zabs_congr (ZT.toZ_eq (sum_entry _ _ _ _ _ zero i))]

#print axioms normTable_differences
#print axioms IntegralLine.norm_value

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
