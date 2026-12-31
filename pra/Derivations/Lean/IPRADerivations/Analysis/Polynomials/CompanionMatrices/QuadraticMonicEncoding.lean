import IPRADerivations.Algebra.QuadraticMatrixProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedAction

/-! # Reading two integral matrices as one quadratic matrix

A scalar matrix has a zero second component. The matrices coding
the two components of a product can be computed separately when
one factor is scalar. The signed sum theorem transfers the codes
of the individual terms to the whole dot product. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.QuadraticMonicBlocks

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ subst_args)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianSignedAction (code subst_code)
open GaussianSignedScalar (signed_sum signed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarCode (x : PTm n) (u : QT n) :=
  x ≐ code u.re ⋏ ZT.eq u.im (ZT.ofNat zero)

def pairCode (x y : PTm n) (u : QT n) :=
  x ≐ code u.re ⋏ y ≐ code u.im

def representsScalar (D : QBody) (m X z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      scalarCode (cell (Syn.shift (Syn.shift X)) (var 1) (var 0))
        (D.cell (var 1) (var 0) (Syn.shift (Syn.shift z)))))

def representsPair (B : QBody) (m X Y w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      pairCode (cell (Syn.shift (Syn.shift X)) (var 1) (var 0))
        (cell (Syn.shift (Syn.shift Y)) (var 1) (var 0))
        (B.cell (var 1) (var 0) (Syn.shift (Syn.shift w)))))

ipra_subst [representsScalar,representsPair] {s}
  [Syn.shift_subst,Syn.subst_shift,scalarCode,pairCode,QBody.cell,QBody.val,
    subst_cell,subst_code,ZT.subst_eq,ZT.subst_ofNat,ZB.subst_val,subst_pairT]

theorem scalar_at {D : QBody} {m X z i j : PTm n}
    (hd : Γ ⊢[PRAAx] representsScalar D m X z)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] scalarCode (cell X i j) (D.cell i j z) := by
  unfold representsScalar at hd
  simp only [scalarCode,QBody.cell,QBody.val]
  ipra_elim hd at i with [hi] using [scalarCode,Syn.subst_up_shift,subst_cell,subst_code,
    QBody.cell,QBody.val,ZB.subst_val,subst_pairT,ZT.subst_eq,ZT.subst_ofNat]
    at j with [hj] using [subst_cell,subst_code,ZB.subst_val,subst_pairT,ZT.subst_eq,ZT.subst_ofNat]

theorem pair_at {B : QBody} {m X Y w i j : PTm n}
    (hb : Γ ⊢[PRAAx] representsPair B m X Y w)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] pairCode (cell X i j) (cell Y i j) (B.cell i j w) := by
  unfold representsPair at hb
  simp only [pairCode,QBody.cell,QBody.val]
  ipra_elim hb at i with [hi] using [pairCode,Syn.subst_up_shift,subst_cell,subst_code,
    QBody.cell,QBody.val,ZB.subst_val,subst_pairT]
    at j with [hj] using [subst_cell,subst_code,ZB.subst_val,subst_pairT]

private theorem dot_code (X Y m i j u : PTm n) (f : ZB) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      qmul (cell (Syn.shift X) (Syn.shift i) (var 0)) (cell (Syn.shift Y) (var 0) (Syn.shift j)) ≐
        code (f.val (var 0) (Syn.shift u)))) :
    Γ ⊢[PRAAx] cell (RationalSquareComposition.mul X Y m) i j ≐ code (f.sum m u) := by
  refine (right_map_cell X Y m m m i j hi hj).eqTrans
    (signed_sum scalarBody f.pos f.neg m (scalarData X Y i j) u (.allImpI ?_))
  simp only [Syn.shift,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans h.allImpOpen

theorem product_code (A B : QBody) (a b : ZT n) (X Y U V m i j z w : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      pairCode (qmul (cell (Syn.shift X) (Syn.shift i) (var 0)) (cell (Syn.shift Y) (var 0) (Syn.shift j)))
        (qmul (cell (Syn.shift U) (Syn.shift i) (var 0)) (cell (Syn.shift V) (var 0) (Syn.shift j)))
        (QT.mul (liftZ a) (liftZ b) (A.cell (Syn.shift i) (var 0) (Syn.shift z))
          (B.cell (var 0) (Syn.shift j) (Syn.shift w))))) :
    Γ ⊢[PRAAx] pairCode (cell (RationalSquareComposition.mul X Y m) i j)
      (cell (RationalSquareComposition.mul U V m) i j) (QBody.product A B a b m i j z w) := by
  let r := QBody.termArgs a b i j z w
  let T := QBody.terms A B
  refine .andI (dot_code X Y m i j r T.re hi hj (.allImpI ?_))
    (dot_code U V m i j r T.im hi hj (.allImpI ?_))
  · simp only [r,QBody.termArgs,Syn.shift,subst_args,subst_pairT]
    ipra_scope k sh Δ
    have e := QBody.terms_at (Γ := Δ) A B (liftZ a) (liftZ b) (sh i) (sh j) (sh z) (sh w) k
    exact h.allImpOpen.andE₁.eqTrans (signed_congr (ZT.eq_symm e.andE₁))
  · simp only [r,QBody.termArgs,Syn.shift,subst_args,subst_pairT]
    ipra_scope k sh Δ
    have e := QBody.terms_at (Γ := Δ) A B (liftZ a) (liftZ b) (sh i) (sh j) (sh z) (sh w) k
    exact h.allImpOpen.andE₂.eqTrans (signed_congr (ZT.eq_symm e.andE₂))

#print axioms scalar_at
#print axioms pair_at
#print axioms product_code

end LeanProofs.IPRA.Analysis.QuadraticMonicBlocks
