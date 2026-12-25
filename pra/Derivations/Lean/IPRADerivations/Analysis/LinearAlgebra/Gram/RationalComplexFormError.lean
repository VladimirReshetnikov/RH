import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Real and imaginary errors of a complex multiplicative functional

For rows R and S, the two matrices record the coordinates of
(R + iS)(xy) − (R + iS)(x)(R + iS)(y) on pairs of basis vectors.
Both transform by congruence whenever the corresponding functional
pairing does. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalMatrixAlgebra (matEq matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F R S L d h : PTm n}

def outer (R S d : PTm n) := matMul (transpose R one d) S d one d

def realError (E d R S : PTm n) :=
  matSub (form E d R) (matSub (outer R R d) (outer S S d) d d) d d

def imagError (E d R S : PTm n) :=
  matSub (form E d S) (matAdd (outer R S d) (outer S R d) d d) d d

ipra_subst outer [subst_matMul,subst_transpose]
ipra_subst realError [subst_matSub,subst_form,subst_outer]
ipra_subst imagError [subst_matSub,subst_matAdd,subst_form,subst_outer]

theorem real_pullback (S : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (form F h (matMul R L one d h))
      (matMul (matMul (transpose L d h) (form E d R) h d d) L h d h) h h) :
    Γ ⊢[PRAAx] matEq (realError F h (matMul R L one d h) (matMul S L one d h))
      (matMul (matMul (transpose L d h) (realError E d R S) h d d) L h d h) h h := by
  unfold realError outer
  ipra_mat_expr [eq]

theorem imag_pullback (R : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (form F h (matMul S L one d h))
      (matMul (matMul (transpose L d h) (form E d S) h d d) L h d h) h h) :
    Γ ⊢[PRAAx] matEq (imagError F h (matMul R L one d h) (matMul S L one d h))
      (matMul (matMul (transpose L d h) (imagError E d R S) h d d) L h d h) h h := by
  unfold imagError outer
  ipra_mat_expr [eq]

#print axioms real_pullback
#print axioms imag_pullback

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
