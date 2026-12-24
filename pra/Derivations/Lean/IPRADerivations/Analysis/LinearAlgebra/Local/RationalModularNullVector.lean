import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingularCollision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueKernelColumn

/-! # A modular null vector from a prime divisor of the determinant

The collision is between square matrix codes. Decoding recovers two
matrices with different residues. Their difference has an integral
column that stays nonzero modulo p and maps into the lattice pI. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBorderScale (border)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalLatticeBox (readRect_integer readRect_key square_collision)

variable {M : PRAModel} {x : M.V} {B d p : PTm 1}

theorem modular_null_vector (hd : le one d ∈ theory M x) (hp : prime p ∈ theory M x)
    (ib : integerRect B d d ∈ theory M x) (div : dvd p (weight B d) ∈ theory M x) :
    ∃ Z Y, integerRect Z d one ∈ theory M x ∧ integerRect Y d one ∈ theory M x ∧
      latticeMem (border p d) d Z ∉ theory M x ∧
      matEq (matMul B Z d d one) (scaleMat (natCode p) Y d one) d one ∈ theory M x := by
  obtain ⟨i,j,hi,hj,ne,hit⟩ := square_collision hp ib div
  have pos := ipra_fact [hp] => le_trans Common.one_le_two hp.andE₁
  refine kernel_column hd pos ib ?_ ?_ hit ?_
  · ipra_derive []
    exact readRect_integer _ _ _ _
  · ipra_derive []
    exact readRect_integer _ _ _ _
  · intro eq
    apply ne
    ipra_derive [pos,hi,hj,eq]
    exact (readRect_key pos hi).eqSymm.eqTrans (eq.eqTrans (readRect_key pos hj))

#print axioms modular_null_vector

end LeanProofs.IPRA.Analysis.RationalCosetCode
