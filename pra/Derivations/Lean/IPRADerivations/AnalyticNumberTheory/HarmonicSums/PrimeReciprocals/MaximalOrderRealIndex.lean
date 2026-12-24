import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRealReconstruction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderFunctionalIndex

/-! # The cyclic index from one real sum of evaluation rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (zeroMat)
open RationalFunctionalPairing (form)
open RationalEmbeddedLength (entries)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n A C r m J B : PTm 1}

open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedTranspose (evenRow)

variable {τ F : PTm 1}

/-- The row programs need only pass the Gaussian basis tests and
approximate a nonzero functional by the sum of their real rows. -/
theorem CyclicInclusion.index_of_real_sum (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (dim : (p.d ≐ two*(n*m)) ∈ theory M x) (count : le two (n*m) ∈ theory M x)
    (b : le one B ∈ theory M x) (j : le one J ∈ theory M x)
    (live : neg (matEq τ (zeroMat one p.d) one p.d) ∈ theory M x) (T : PTm 1) (U W : PTm 2) :
    let H := form p.enlarged.E p.d τ
    let Z := p.d*(F*p.enlarged.D) + (n*m)*B
    let t := pairingThreshold p.enlarged H J Z T
    let s := PeakPlan.choose p.enlarged (n*m) J B t
    let Q := s.Q (n*m) B
    let g := PlaceRows.orbit U W (transportMatrix p p S) p.d
    g.tests M x p.enlarged n m Q (J*Q) (Q*B) →
    entries (matSub (scaleMat (natCode Q) τ one p.d)
      (matMul (evenRow p.d) (g.matrix p.d m) one p.d p.d) one p.d) one p.d F ∈ theory M x →
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  intro H Z t s Q g tests trace
  have hm := ipra_fact [count] => OrderTactics.one_le_of_mul_right (le_trans Common.one_le_two count)
  obtain ⟨Y,E,cap,err,eq⟩ := tests.reconstruct dim hm c.cyclic.descent.periodic.source trace
  exact c.index_of_functional (J := J) (Z := Z) (Y := Y) (E := E)
    f orig dim count b j live T U W tests cap err eq

#print axioms CyclicInclusion.index_of_real_sum

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
