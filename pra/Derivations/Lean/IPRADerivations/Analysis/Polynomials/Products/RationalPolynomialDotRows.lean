import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDot
import IPRADerivations.Core.SpecializeTactic

/-! # Rows of polynomial dot products

The factors may be stored in separate tables, in either order.
It suffices to match the entries of the two participating columns.
The resulting row identity concerns values at every argument. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8100

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDot

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A P Q C F D d b k i j r x y : PTm n}

def matchedColumns (P Q F D x y r j b : PTm n) := Fm.all (lt (var 0) (Syn.shift b) ⟶
  cell (Syn.shift P) (var 0) (Syn.shift x) ≐ cell (Syn.shift F) (var 0) (Syn.shift r) ⋏
  cell (Syn.shift Q) (var 0) (Syn.shift y) ≐ cell (Syn.shift D) (var 0) (Syn.shift j))

def sameDot (C F D d r j b : PTm n) := Fm.all
  (value (Syn.shift C) (Syn.shift d+Syn.shift d) (var 0) ≐
    value (dot (Syn.shift F) (Syn.shift D) (Syn.shift d) (Syn.shift r) (Syn.shift j) (Syn.shift b))
      (Syn.shift d+Syn.shift d) (var 0))

def dotRow (A F D d b k i r : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  sameDot (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift F) (Syn.shift D)
    (Syn.shift d) (Syn.shift r) (var 0) (Syn.shift b))

ipra_subst matchedColumns [Syn.subst_shift,Syn.shift_subst,subst_cell]
ipra_subst sameDot [Syn.subst_shift,Syn.shift_subst,subst_value,subst_dot]
ipra_subst dotRow [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_sameDot]

theorem dotRow_at (row : Γ ⊢[PRAAx] dotRow A F D d b k i r) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] sameDot (cell A i j) F D d r j b := by
  ipra_elim row at j with [hj] using [dotRow,subst_sameDot,subst_cell]

theorem sameDot_at (z : PTm n) (e : Γ ⊢[PRAAx] sameDot C F D d r j b) :
    Γ ⊢[PRAAx] value C (d+d) z ≐ value (dot F D d r j b) (d+d) z := by
  ipra_elim e at z using [sameDot,subst_value,subst_dot]

theorem value_addend (P Q d x y b z : PTm n) :
    Γ ⊢[PRAAx] value (dot P Q d x y (succ b)) (d+d) z ≐
      qadd (value (dot P Q d x y b) (d+d) z)
        (qmul (value (cell P b x) d z) (value (cell Q b y) d z)) :=
  (congr (dot_succ _ _ _ _ _ _)).eqTrans
    ((add _ _ _ _).eqTrans (qadd_congr (.eqRefl _) (mul _ _ _ _ _)))

theorem matched_value (d z : PTm n) (h : Γ ⊢[PRAAx] matchedColumns P Q F D x y r j b) :
    Γ ⊢[PRAAx] value (dot P Q d x y b) (d+d) z ≐ value (dot F D d r j b) (d+d) z := by
  ipra_induct_upto b
  · exact congr ((dot_zero _ _ _ _ _).eqTrans (dot_zero _ _ _ _ _).eqSymm)
  · ipra_step [ih,ht] using [subst_dot,subst_value]
    have c := h.allOpen.wk.wk.impE ht
    exact (value_addend _ _ _ _ _ _ _).eqTrans
      ((qadd_congr ih (qmul_congr (congr c.andE₁) (congr c.andE₂))).eqTrans
        (value_addend _ _ _ _ _ _ _).eqSymm)

theorem reversed_value (P Q d x y b z : PTm n) :
    Γ ⊢[PRAAx] value (dot P Q d x y b) (d+d) z ≐ value (dot Q P d y x b) (d+d) z := by
  ipra_induct_upto b
  · exact congr ((dot_zero _ _ _ _ _).eqTrans (dot_zero _ _ _ _ _).eqSymm)
  · ipra_step [ih,_ht] using [subst_dot,subst_value]
    exact (value_addend _ _ _ _ _ _ _).eqTrans
      ((qadd_congr ih (qmul_commutative _ _)).eqTrans (value_addend _ _ _ _ _ _ _).eqSymm)

theorem same_dot_of_eq (e : Γ ⊢[PRAAx] C ≐ dot F D d r j b) :
    Γ ⊢[PRAAx] sameDot C F D d r j b := by
  unfold sameDot
  ipra_enter with [e] using [subst_dot]
  exact congr e

theorem same_dot_of_entries (e : Γ ⊢[PRAAx] C ≐ dot P Q d x y b)
    (h : Γ ⊢[PRAAx] matchedColumns P Q F D x y r j b) :
    Γ ⊢[PRAAx] sameDot C F D d r j b := by
  unfold sameDot
  ipra_enter with [e,h] using [subst_dot,subst_matchedColumns]
  exact (congr e).eqTrans (matched_value _ _ h)

theorem same_dot_of_reversed (e : Γ ⊢[PRAAx] C ≐ dot P Q d x y b)
    (h : Γ ⊢[PRAAx] matchedColumns P Q D F x y j r b) :
    Γ ⊢[PRAAx] sameDot C F D d r j b := by
  unfold sameDot
  ipra_enter with [e,h] using [subst_dot,subst_matchedColumns]
  exact (congr e).eqTrans ((matched_value _ _ h).eqTrans (reversed_value _ _ _ _ _ _ _))

#print axioms same_dot_of_entries
#print axioms same_dot_of_reversed

end LeanProofs.IPRA.Analysis.RationalPolynomialDot
