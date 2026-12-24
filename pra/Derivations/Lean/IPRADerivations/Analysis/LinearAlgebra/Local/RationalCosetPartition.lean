import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetSelection
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridSublattice

/-! # Partition a box among the cosets of an integral lattice

Assume a variation bound on the unrestricted test along coordinate
lines. Every part is close to the count in the specified coset,
even if restricting the test increases its variation. -/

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
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open CloseExtrema (close)

variable {M : PRAModel} {x : M.V} {A C Y d L : PTm 1} {F : PTm 2} {K : PTm 1}

def boxSum (F : PTm 2) (A d L : PTm 1) :=
  ap2 (sumF F) (pw (L * weight A d) d) (var 0)

def blockError (A d L K : PTm 1) := width A d * (d * (pw L (pred d) * K))

theorem partition
    (ia : integerMatrix A d ∈ theory M x) (nz : nonzero (determinant A d) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hC : integerRect C d one ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) (hL : le one L ∈ theory M x)
    (reg : ResidueGrid.regular M x F (L * weight A d) d K) :
    LatticeCount.partition M x (weight A d) (boxSum F A d L)
      (fun t => close (blockError A d L K) t (boxSum (restrict F A C Y d L) A d L) ∈ theory M x) :=
  reg.selected_partition hL nz (grouping ia nz hd)
    (ipra_fact [ia,nz,iy] => code_lt ia nz iy) (selection F Y ia nz hd hC hL)
    (of_derivation .nil (.eqRefl _)) (of_derivation .nil (.eqRefl _)) (of_derivation .nil (le_refl _))

#print axioms partition

end LeanProofs.IPRA.Analysis.RationalCosetCode
