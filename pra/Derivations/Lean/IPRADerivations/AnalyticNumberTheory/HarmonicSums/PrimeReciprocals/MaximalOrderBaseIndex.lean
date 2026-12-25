import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLowerTraceTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceFunctional
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitBasisTests
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderRealIndex

/-! # The cyclic index using only the original evaluation rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

open RationalCosetCode (factorMatrix)
open RationalEmbeddedLength (entries)
open RationalMatrixAlgebra (matMul)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)
open RationalSignedTranspose (evenPrefix)
open RationalBlockTriangular (zeroMat)
open RationalFunctionalPairing (form)
open RationalMatrixAlgebra (matEq)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}
variable {A C r m β J B H : PTm 1}

/-- Only the original block of rows is tested. All constants for the
translates and the trace are computed before choosing the precision. -/
theorem CyclicInclusion.index_of_base_rows (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A C r)
    (orig : matEq (matMul S I p.d p.d q.d) I p.d q.d ∈ theory M x)
    (dim : (p.d ≐ two*(n*m)) ∈ theory M x) (count : le two (n*m) ∈ theory M x)
    (b : le one B ∈ theory M x) (j : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x)
    (T : PTm 1) (U V : PTm 2) :
    let S' := transportMatrix p p S
    let D := p.d * orbitHeightBound S' p.d n
    let J' := two*J*D
    let B' := two*B*D*D
    let W := relativeTrace p q S P n
    let τ := matMul β W one q.d p.d
    let F := q.d*(H*succ (RationalEntryHeight.height W q.d p.d))
    let Z := p.d*(F*p.enlarged.D) + (n*m)*B'
    let t := pairingThreshold p.enlarged (form p.enlarged.E p.d τ) J' Z T
    let s := PeakPlan.choose p.enlarged (n*m) J' B' t
    let Q := s.Q (n*m) B'
    let G := (PlaceRows.orbit U V S' p.d).matrix p.d m
    (∀ k, lt k m ∈ theory M x → GaussianRowTest M x p.enlarged
      (inst2 U k (var 0)) (inst2 V k (var 0)) Q (J*Q) (Q*B)) →
    entries (matSub (scaleMat (natCode Q) β one q.d)
      (matMul (evenPrefix G p.d m) (factorMatrix p.basis I p.d q.d) one p.d q.d)
      one q.d) one q.d H ∈ theory M x →
    le n (maximalCyclicQuotient p q S P n).card ∈ theory M x := by
  intro S' D J' B' W τ F Z t s Q G base trace
  have pos := ipra_fact [ord := c.cyclic.generator.source] => ord.andE₂.andE₂.andE₂.andE₂
  have hd : le one D ∈ theory M x :=
    ipra_fact [pos] => Common.one_le_mul _ _ pos (Common.one_le_succ _)
  have jb : le one J' ∈ theory M x := by
    unfold J'
    ipra_derive [hd,j]
    ipra_pos
  have bb : le one B' ∈ theory M x := by
    unfold B'
    ipra_derive [hd,b]
    ipra_pos
  have tests := c.cyclic.descent.periodic.orbit_tests U V base
  have sum := c.trace_error ((PlaceRows.orbit U V S' p.d).matrix_stacked dim) dim trace
  exact c.index_of_real_sum (F := F) f orig dim count bb jb (c.trace_live live) T U V tests sum

#print axioms CyclicInclusion.index_of_base_rows

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
