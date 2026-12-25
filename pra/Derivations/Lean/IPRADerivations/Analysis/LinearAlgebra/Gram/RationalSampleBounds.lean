import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexFormError
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryPullback
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Bounds for complex samples before rounding

The inputs are two rational coordinate rows of size at most A.
The two coordinates of the multiplication error have size at most
H after multiplication by Q. A rectangular substitution preserves
the same precision scale, with explicit changes to A and H. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianRationalRowIndependence (transpose)
open RationalEmbeddedLength (entries entries_mul entries_pullback)
open RationalMatrixAlgebra (matMul matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

structure SampleBounds (M : PRAModel) (x : M.V) (E d R S Q A H : PTm 1) : Prop where
  realRow : entries R one d A ∈ theory M x
  imagRow : entries S one d A ∈ theory M x
  realProduct : entries (scaleMat (natCode Q) (realError E d R S) d d) d d H ∈ theory M x
  imagProduct : entries (scaleMat (natCode Q) (imagError E d R S) d d) d d H ∈ theory M x

variable {M : PRAModel} {x : M.V} {E F d h R S Q A H L J : PTm 1}

theorem SampleBounds.pullback (b : SampleBounds M x E d R S Q A H)
    (l : entries L d h J ∈ theory M x)
    (re : matEq (form F h (matMul R L one d h))
      (matMul (matMul (transpose L d h) (form E d R) h d d) L h d h) h h ∈ theory M x)
    (im : matEq (form F h (matMul S L one d h))
      (matMul (matMul (transpose L d h) (form E d S) h d d) L h d h) h h ∈ theory M x) :
    SampleBounds M x F h (matMul R L one d h) (matMul S L one d h) Q
      (d*(A*J)) (d*(J*(d*(H*J)))) := by
  refine ⟨ipra_fact [r := b.realRow,l] => entries_mul r l,
    ipra_fact [s := b.imagRow,l] => entries_mul s l,?_,?_⟩
  · ipra_derive [re,l,t := b.realProduct]
    exact entries_pullback (real_pullback S re) t l
  · ipra_derive [im,l,t := b.imagProduct]
    exact entries_pullback (imag_pullback R im) t l

#print axioms SampleBounds.pullback

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
