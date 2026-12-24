import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetFilter
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridSelection

/-! # A lattice coset selects a block of offsets

On joined words the label of the point agrees with the quotient
of the key. The same block works for every coarse word. -/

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

variable {M : PRAModel} {x : M.V} {A C Y d L : PTm 1}

theorem selection (F : PTm 2) (Y : PTm 1)
    (ia : integerMatrix A d ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hC : integerRect C d one ∈ theory M x)
    (hL : le one L ∈ theory M x) :
    ResidueGrid.selection M x F (restrict F A C Y d L) key L (weight A d) d
      (pairT A d) (width A d) (code A d Y) := by
  intro w r _ hr
  dsimp only
  rw [restrict_at]
  ipra_derive [ia,nz,hd,hC,hL,hr]
  exact congrMul (Common.congrEqb (.eqRefl _) (quotient_of_refined w ia nz hd hC hL hr).eqSymm)
    (.eqRefl _)

#print axioms selection

end LeanProofs.IPRA.Analysis.RationalCosetCode
