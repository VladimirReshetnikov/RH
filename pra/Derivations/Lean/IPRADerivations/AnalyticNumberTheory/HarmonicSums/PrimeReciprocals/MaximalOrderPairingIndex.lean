import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairingRecovery
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderRecoveryIndex

/-! # The cyclic index from a fixed matrix pairing -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (matAdd)
open RationalEmbeddedLength (entries)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m J B : PTm 1}

variable {H Y E Z L : PTm 1}

/-- An approximate factorization of a fixed nonsingular form replaces
the recovery test. L and Z bound the dual and the error divided by Q. -/
theorem CyclicInclusion.index_of_pairing (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (dim : (p.d ≐ two*(n*m)) ∈ theory M x) (count : le two (n*m) ∈ theory M x)
    (b : le one B ∈ theory M x) (l : le one L ∈ theory M x)
    (nz : nonzero (determinant H p.d) ∈ theory M x) (T : PTm 1) (U W : PTm 2) :
    let t := pairingThreshold p.enlarged H L Z T
    let s := PeakPlan.choose p.enlarged (n*m) J B t
    let Q := s.Q (n*m) B
    let g := PlaceRows.orbit U W (transportMatrix p p S) p.d
    g.tests M x p.enlarged n m Q (J*Q) (Q*B) →
    entries Y p.d p.d (L*Q) ∈ theory M x →
    entries E p.d p.d (Q*Z) ∈ theory M x →
    matEq (scaleMat (natCode (Q*Q)) H p.d p.d)
      (matAdd (matMul Y (g.matrix p.d m) p.d p.d p.d) E p.d p.d) p.d p.d ∈ theory M x →
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  intro t s Q g tests dual err approx
  have hd := ipra_fact [ord := c.cyclic.descent.periodic.source] => ord.andE₂.andE₂.andE₂.andE₂
  exact c.index_of_recovery f orig dim count b t U W tests
    (SquareRecovery.of_pairing (p := p.enlarged) (Z := Z) J T hd l count b nz dual err approx)

#print axioms CyclicInclusion.index_of_pairing

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
