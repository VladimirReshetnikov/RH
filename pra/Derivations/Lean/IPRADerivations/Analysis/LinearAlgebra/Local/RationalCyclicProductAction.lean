import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed

/-! # Checking a multiplicative action on basis vectors

Commutativity exchanges the input with a standard column. The
identity for that basis vector then gives the corresponding
column of the regular matrix identity for any input. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalCoupled (algMul_comm)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg algMul regRep subst_regRep
  stdCol subst_stdCol matMul_stdCol colOfMat colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e S d j : PTm n}

def respects (E S d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    let k := Syn.shift d
    let A := Syn.shift S
    let v := stdCol k (var 0)
    matEq (matMul (regRep (Syn.shift E) k (matMul A v k k one)) A k k k)
      (matMul A (regRep (Syn.shift E) k v) k k k) k k)

ipra_subst respects [subst_matEq,subst_matMul,subst_regRep,subst_stdCol]

theorem respects_basis (h : Γ ⊢[PRAAx] respects E S d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq (matMul (regRep E d (matMul S (stdCol d j) d d one)) S d d d)
      (matMul S (regRep E d (stdCol d j)) d d d) d d := by
  ipra_elim h at j with [hj] using [respects,subst_matEq,subst_matMul,subst_regRep,subst_stdCol]

private theorem action_column (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] respects E S d) (X : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq
      (colOfMat (matMul (regRep E d (matMul S X d d one)) S d d d) j d)
      (colOfMat (matMul S (regRep E d X) d d d) j d) d one := by
  let v := stdCol d j
  let Y := matMul S X d d one
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_stdCol (matMul (regRep E d Y) S d d d) d d j hj),
    matMul_assoc (regRep E d Y) S v d d d one,
    algMul_comm c Y (matMul S v d d one),
    matMul_replace_left X one (respects_basis h hj),
    matMul_assoc S (regRep E d v) X d d d one,
    matMul_congr_right S d d one (algMul_comm c v X),
    matEq_symm (matMul_assoc S (regRep E d X) v d d d one),
    matMul_stdCol (matMul S (regRep E d X) d d d) d d j hj]

theorem respects_matrix (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] respects E S d) (X : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (regRep E d (matMul S X d d one)) S d d d)
      (matMul S (regRep E d X) d d d) d d := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [c,h] using [subst_isCommRatAlg,subst_respects,subst_rationalEq,
    subst_cell,subst_matMul,subst_regRep]
  ipra_scope [_,_] sh _
  have col := action_column c h (sh X) hj
  exact ipra_chain rationalEq_trans [rationalEq_of_eq (colOfMat_at _ _ _ _ hi).eqSymm,
    matEq_at col hi (le_refl one),rationalEq_of_eq (colOfMat_at _ _ _ _ hi)]

theorem respects_at (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] respects E S d) (X Y : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul S (algMul E d X Y) d d one)
      (algMul E d (matMul S X d d one) (matMul S Y d d one)) d one :=
  matEq_symm (matEq_trans (matMul_replace_left Y one (respects_matrix c h X))
    (matMul_assoc S (regRep E d X) Y d d d one))

#print axioms subst_respects
#print axioms respects_basis
#print axioms respects_matrix
#print axioms respects_at

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
