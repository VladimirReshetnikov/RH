import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetPartition

/-! # Discrepancy between a full box and a single lattice coset

Compare the full sum with the index times the restricted sum.
Summing the individual errors over the blocks costs the index. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open CloseExtrema (close)

variable {M : PRAModel} {x : M.V} {A C Y d L : PTm 1} {F : PTm 2} {K : PTm 1}

def balanced (F : PTm 2) (A C Y d L K : PTm 1) :=
  close (weight A d * blockError A d L K) (boxSum F A d L)
    (weight A d * boxSum (restrict F A C Y d L) A d L)

theorem balance
    (ia : integerMatrix A d ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hC : integerRect C d one ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (hL : le one L ∈ theory M x)
    (reg : ResidueGrid.regular M x F (L * weight A d) d K) :
    balanced F A C Y d L K ∈ theory M x :=
  (partition ia nz hd hC iy hL reg).bound (fun _ h => h)

#print axioms balance

end LeanProofs.IPRA.Analysis.RationalCosetCode
