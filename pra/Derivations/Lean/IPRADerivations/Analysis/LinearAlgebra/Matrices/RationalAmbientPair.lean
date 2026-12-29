import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAmbientCompression

/-! # Two actions induced by a common ambient operator

The comparison maps intertwine in both directions. Columns fixed by
either induced action lift to columns fixed by the ambient operator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d l S C T D H A B X : PTm n}

def ambientPair (d l S C T D H A B : PTm n) :=
  matEq (matMul H S l l d) (matMul S A l d d) l d ⋏
  matEq (matMul H T l l d) (matMul T B l d d) l d ⋏
  matEq (matMul A C d d l) (matMul C H d l l) d l ⋏
  matEq (matMul B D d d l) (matMul D H d l l) d l

ipra_subst ambientPair [subst_matEq,subst_matMul]

theorem ambientPair.forward (h : Γ ⊢[PRAAx] ambientPair d l S C T D H A B) :
    let E := matMul C T d l d
    Γ ⊢[PRAAx] matEq (matMul A E d d d) (matMul E B d d d) d d :=
  compression_link h.andE₂.andE₂.andE₁ h.andE₂.andE₁

theorem ambientPair.backward (h : Γ ⊢[PRAAx] ambientPair d l S C T D H A B) :
    let E := matMul D S d l d
    Γ ⊢[PRAAx] matEq (matMul B E d d d) (matMul E A d d d) d d :=
  compression_link h.andE₂.andE₂.andE₂ h.andE₁

theorem ambientPair.source (h : Γ ⊢[PRAAx] ambientPair d l S C T D H A B)
    (f : Γ ⊢[PRAAx] matEq (matMul A X d d d) X d d) :
    Γ ⊢[PRAAx] matEq (matMul H (matMul S X l d d) l l d) (matMul S X l d d) l d :=
  compression_fixes h.andE₁ f

theorem ambientPair.target (h : Γ ⊢[PRAAx] ambientPair d l S C T D H A B)
    (f : Γ ⊢[PRAAx] matEq (matMul B X d d d) X d d) :
    Γ ⊢[PRAAx] matEq (matMul H (matMul T X l d d) l l d) (matMul T X l d d) l d :=
  compression_fixes h.andE₂.andE₁ f

#print axioms subst_ambientPair
#print axioms ambientPair.forward
#print axioms ambientPair.backward
#print axioms ambientPair.source
#print axioms ambientPair.target

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
