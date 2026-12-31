import IPRADerivations.Algebra.QuadraticSumExchange
import IPRADerivations.Algebra.QuadraticTwoSided

/-! # Associativity of variable-size quadratic matrix products

For a fixed output entry the two parenthesizations sum the rows
and the columns of the table with entries Aᵢₖ (Xₖₗ Bₗⱼ). -/

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (args subst_args liftQ liftZ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def tripleArgs (a b : ZT n) (i j x y z : PTm n) :=
  args a b (pairT i (pairT j (pairT x (pairT y z))))

private def tripleCell (A X B : QBody) : QT 11 :=
  let a : ZT 11 := ⟨var 2,var 3⟩
  let b : ZT 11 := ⟨var 4,var 5⟩
  QT.mul a b (A.cell (var 6) (var 1) (var 8))
    (QT.mul a b (X.cell (var 1) (var 0) (var 9)) (B.cell (var 0) (var 7) (var 10)))

private def triple (A X B : QBody) := bundle (tripleCell A X B)

private theorem triple_at (A X B : QBody) (a b : ZT n) (i j x y z k l : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((triple A X B).cell k l (tripleArgs a b i j x y z))
      (QT.mul a b (A.cell i k x) (QT.mul a b (X.cell k l y) (B.cell l j z))) := by
  have e := bundle_at (Γ := Γ) (tripleCell A X B) l ![k,a.pos,a.neg,b.pos,b.neg,i,j,x,y,z]
  simp only [tripleCell,QT.mul,cell,val,ZB.subst_val,subst_pairT,ZT.subst_add,ZT.subst_mul] at e
  exact e

theorem lift_cell (A : QBody) (i j x : PTm n) :
    liftQ (A.cell i j x) = A.cell (Syn.shift i) (Syn.shift j) (Syn.shift x) := by
  simp only [liftQ,liftZ,cell,val,ZB.subst_val,subst_pairT,Syn.shift]

private theorem triple_row (A X B : QBody) (a b : ZT n) (N i j x y z k : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((terms A (X.mul B)).val k (termArgs a b i j x (mulArgs a b N y z)))
      ((triple A X B).sum N (pairT k (tripleArgs a b i j x y z))) := by
  apply QT.derive a b
  refine (QT.toQ_eq a b (outer_term A X B a b N i j x y z k)).trans ?_
  symm
  apply QT.toQ_eq
  refine sum_mul _ (terms X B) a b (A.cell i k x) N _ (termArgs a b k j y z) (.allImpI ?_)
  rw [lift_cell]
  simp only [termArgs,tripleArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope l sh Δ
  apply QT.derive (liftZ a) (liftZ b)
  refine (QT.toQ_eq _ _ (triple_at A X B _ _ (sh i) (sh j) (sh x) (sh y) (sh z) (sh k) l)).trans ?_
  rw [QT.toQ_mul,QT.toQ_mul (z := A.cell _ _ _)]
  exact congrArg (QT.toQ Δ (liftZ a) (liftZ b) (A.cell (sh i) (sh k) (sh x)) * ·)
    (QT.toQ_eq _ _ (terms_at X B _ _ (sh k) (sh j) (sh y) (sh z) l)).symm

private theorem triple_col (A X B : QBody) (a b : ZT n) (M i j x y z l : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((terms (A.mul X) B).val l (termArgs a b i j (mulArgs a b M x y) z))
      ((triple A X B).transpose.sum M (pairT l (tripleArgs a b i j x y z))) := by
  apply QT.derive a b
  refine (QT.toQ_eq a b (terms_at (A.mul X) B a b i j _ z l)).trans ?_
  rw [QT.toQ_mul,QT.toQ_eq _ _ (mul_at A X _ _ _ _ _ _ _),_root_.mul_comm,← QT.toQ_mul]
  symm
  apply QT.toQ_eq
  refine sum_mul _ (terms A X) a b (B.cell l j z) M _ (termArgs a b i l x y) (.allImpI ?_)
  rw [lift_cell]
  simp only [termArgs,tripleArgs,Syn.shift,subst_args,subst_pairT]
  ipra_scope k sh Δ
  apply QT.derive (liftZ a) (liftZ b)
  refine (QT.toQ_eq _ _ ((triple A X B).transpose_at k (sh l) _)).trans ?_
  refine (QT.toQ_eq _ _ (triple_at A X B _ _ (sh i) (sh j) (sh x) (sh y) (sh z) k (sh l))).trans ?_
  simp only [QT.toQ_mul]
  rw [← _root_.mul_assoc,_root_.mul_comm]
  refine congrArg (QT.toQ Δ (liftZ a) (liftZ b) (B.cell (sh l) (sh j) (sh z)) * ·) ?_
  rw [← QT.toQ_mul]
  exact (QT.toQ_eq _ _ (terms_at A X _ _ (sh i) (sh l) (sh x) (sh y) k)).symm

theorem product_assoc (A X B : QBody) (a b : ZT n) (M N i j x y z : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (twoSided A X B a b M N i j x y z)
      (product (A.mul X) B a b N i j (mulArgs a b M x y) z) := by
  refine sum_exchange (terms A (X.mul B)) (terms (A.mul X) B) (triple A X B)
    M N (termArgs a b i j x (mulArgs a b N y z)) (termArgs a b i j (mulArgs a b M x y) z)
    (tripleArgs a b i j x y z) (.allImpI ?_) (.allImpI ?_)
  · simp only [tripleArgs,termArgs,mulArgs,Syn.shift,subst_args,subst_pairT]
    exact triple_row A X B _ _ _ _ _ _ _ _ _
  · simp only [tripleArgs,termArgs,mulArgs,Syn.shift,subst_args,subst_pairT]
    exact triple_col A X B _ _ _ _ _ _ _ _ _

#print axioms lift_cell
#print axioms product_assoc

end LeanProofs.IPRA.QBody
