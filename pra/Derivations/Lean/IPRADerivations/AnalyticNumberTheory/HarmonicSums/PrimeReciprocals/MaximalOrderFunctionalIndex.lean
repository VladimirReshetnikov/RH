import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalNonsingular
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderPairingIndex

/-! # The cyclic index using a nonzero functional -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (matAdd zeroMat)
open RationalFunctionalPairing (form nonsingular)
open RationalEmbeddedLength (entries)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m J B : PTm 1}

variable {τ Y E Z L : PTm 1}

/-- Any fixed nonzero rational functional provides a nonsingular
pairing. It suffices to approximate that pairing in the row tests. -/
theorem CyclicInclusion.index_of_functional (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (dim : (p.d ≐ two*(n*m)) ∈ theory M x) (count : le two (n*m) ∈ theory M x)
    (b : le one B ∈ theory M x) (l : le one L ∈ theory M x)
    (live : neg (matEq τ (zeroMat one p.d) one p.d) ∈ theory M x) (T : PTm 1) (U W : PTm 2) :
    let H := form p.enlarged.E p.d τ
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
  have nz := ipra_fact [ord := c.cyclic.descent.periodic.source,live] => nonsingular ord.andE₁ live
  exact c.index_of_pairing (J := J) (Z := Z) (Y := Y) (E := E) f orig dim count b l nz T U W

#print axioms CyclicInclusion.index_of_functional

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
