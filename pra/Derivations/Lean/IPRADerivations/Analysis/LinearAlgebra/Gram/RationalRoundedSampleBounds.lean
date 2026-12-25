import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSampleBounds

/-! # Preserving sample estimates under rounding

A fixed absolute error per coordinate gives bounds proportional to
the scale for both rounded rows and both product residuals. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalDeterminantFamily (boundedEntries)
open RationalEmbeddedLength (entries entries_perturb)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)

structure RoundedSampleBounds (M : PRAModel) (x : M.V) (E d U V Q L Δ : PTm 1) : Prop where
  realRow : entries U one d L ∈ theory M x
  imagRow : entries V one d L ∈ theory M x
  realProduct : entries (realResidual E d Q U V) d d Δ ∈ theory M x
  imagProduct : entries (imagResidual E d Q U V) d d Δ ∈ theory M x

variable {M : PRAModel} {x : M.V} {E d D X Y U V Q A H c : PTm 1}

theorem SampleBounds.rounded (b : SampleBounds M x E d X Y Q A H)
    (hq : le one Q ∈ theory M x) (table : boundedEntries E d d D ∈ theory M x)
    (u : entries (matSub (scaleMat (natCode Q) X one d) U one d) one d c ∈ theory M x)
    (v : entries (matSub (scaleMat (natCode Q) Y one d) V one d) one d c ∈ theory M x) :
    RoundedSampleBounds M x E d U V Q (Q*(A+c)) (Q*productCost d D A H c) := by
  refine ⟨ipra_fact [hq,r := b.realRow,u] => entries_perturb hq r u,
    ipra_fact [hq,s := b.imagRow,v] => entries_perturb hq s v,?_,?_⟩
  · ipra_derive [hq,table,r := b.realRow,s := b.imagRow,u,v,e := b.realProduct]
    exact real_rounded hq table r s u v e
  · ipra_derive [hq,table,r := b.realRow,s := b.imagRow,u,v,e := b.imagProduct]
    exact imag_rounded hq table r s u v e

#print axioms SampleBounds.rounded

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
