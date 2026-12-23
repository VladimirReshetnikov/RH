import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicWordAgreement
import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangle
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSquareBlockActions
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReduction

/-! # Lifts of multiplication blocks in the polynomial basis

Lift every coefficient of every entry before taking multiplication
matrices. The resulting coordinate rectangle reduces to the original
one. Neither modulus needs to be prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Algebra.PolynomialWords
open LeanProofs.IPRA.Algebra.FiniteAlgebra
  (residueRelation subst_residueRelation residue_relation_section residue_relation_lt
   agreement_pad reduced_product_agreement)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q f r s i j u v x : PTm n}

private def repackCell : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let p := fstT a
  let f := fstT b
  let c := sndT b
  residueRelation p (sndT a) f (entry (pw p f) (fstT c) (sndT c) (var 1) (var 0))

def repackEntries (p q f r s A : PTm n) :=
  pack repackCell (pw q f) r s (pairT (pairT p q) (pairT f (pairT r A)))

def liftRectangle (p q f H r s A : PTm n) :=
  fieldRectangle q f (residueRelation p q f H) r s (repackEntries p q f r s A)

ipra_subst repackEntries [subst_pack]
ipra_subst liftRectangle [subst_fieldRectangle,subst_residueRelation,subst_repackEntries]

theorem repackEntries_at (p f A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] entry (pw q f) r (repackEntries p q f r s A) i j ≐
      residueRelation p q f (entry (pw p f) r A i j) := by
  refine (pack_at _ _ (pw_one_le hq f) hi hj).eqTrans
    ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
      (rem_of_lt (Common.pos_of_one_le (pw_one_le hq f)) (residue_relation_lt _ _ _ _ hq)))
  ipra_eval [repackCell,subst_residueRelation,subst_entry,pw]

theorem monomial_agreement (N v : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] primeWordAgreement q p N (xw q v) (xw p v) := by
  unfold primeWordAgreement
  ipra_enter [_hi] with [hq,hp] using [subst_xw]
  exact (congrAp2 remF (monomial_digit _ _ hq) (.eqRefl _)).eqTrans
    ((rem_of_lt (Common.pos_of_two_le hp) (lt_of_le_of_lt (Common.eqb_le_one _ _) hp)).eqTrans
      (monomial_digit _ _ hp).eqSymm)

theorem matrix_entry_lift (H : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] le p q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hx : Γ ⊢[PRAAx] lt x (pw p f)) (hv : Γ ⊢[PRAAx] lt v f) (hu : Γ ⊢[PRAAx] lt u f) :
    Γ ⊢[PRAAx] rem (entry q f (multiplicationMatrix q f (residueRelation p q f H)
      (residueRelation p q f x)) v u) p ≐ entry p f (multiplicationMatrix p f H x) v u := by
  have l := le_trans Common.one_le_two hp
  have d := le_trans l h
  refine (congrAp2 remF (matrix_entry_of_pos _ _ d hv hu) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (matrix_entry_of_pos _ _ l hv hu).eqSymm)
  exact reduced_product_agreement d l hd (WordField.fits f) (residue_relation_section f H l h)
    (agreement_pad _ d l (residue_relation_lt p q f x d) hx (residue_relation_section f x l h))
    (monomial_agreement _ v (le_trans hp h) hp) u hu

private theorem liftRectangle_cell (H A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hf : Γ ⊢[PRAAx] le one f) (h : Γ ⊢[PRAAx] le p q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (hu : Γ ⊢[PRAAx] lt u f) (hv : Γ ⊢[PRAAx] lt v f) :
    Γ ⊢[PRAAx] entry p (f*r) (changeBase q p (f*r) (f*s) (liftRectangle p q f H r s A))
      (i*f+u) (j*f+v) ≐ entry p (f*r) (fieldRectangle p f H r s A) (i*f+u) (j*f+v) := by
  have l := le_trans Common.one_le_two hp
  have d := le_trans l h
  unfold liftRectangle
  refine (changeBase_at _ _ l (block_lt hi hu) (block_lt hj hv)).eqTrans
    ((congrAp2 remF (fieldRectangle_at_of_bounds _ _ d hf hi hj hu hv) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (fieldRectangle_at_of_bounds _ _ l hf hi hj hu hv).eqSymm))
  ipra_rw [repackEntries_at p f A d hi hj] using [subst_entry,subst_multiplicationMatrix,subst_residueRelation]
  exact matrix_entry_lift H hp h hd (entry_lt _ _ _ _ (pw_one_le l f)) hv hu

theorem liftRectangle_lt (p f H r s A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (liftRectangle p q f H r s A) (size q (f*r) (f*s)) :=
  fieldRectangle_lt_of_pos _ _ _ _ _ hq

theorem liftRectangle_project (H r s A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hf : Γ ⊢[PRAAx] le one f) (h : Γ ⊢[PRAAx] le p q) (hd : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] changeBase q p (f*r) (f*s) (liftRectangle p q f H r s A) ≐
      fieldRectangle p f H r s A := by
  have l := le_trans Common.one_le_two hp
  refine ext_squareBlocks l hf (changeBase_lt _ _ _ _ l) (fieldRectangle_lt_of_pos _ _ _ _ _ l) ?_
  unfold agreeSquareBlocks agreeSquareRow
  ipra_enter [hi,hj] with [hp,hf,h,hd,l] using
    [subst_squareBlock,subst_changeBase,subst_liftRectangle,subst_fieldRectangle,dvd]
  refine ext l (squareBlock_lt _ _ _ _ _ _ l) (squareBlock_lt _ _ _ _ _ _ l) ?_
  unfold agree sameColumn
  ipra_enter [hv,hu] with [hp,hf,h,hd,l,hi,hj] using
    [subst_entry,subst_squareBlock,subst_changeBase,subst_liftRectangle,subst_fieldRectangle,dvd]
  exact (squareBlock_entry _ l hi hj hu hv).eqTrans
    ((liftRectangle_cell _ _ hp hf h hd hi hj hu hv).eqTrans (squareBlock_entry _ l hi hj hu hv).eqSymm)

#print axioms repackEntries_at
#print axioms matrix_entry_lift
#print axioms liftRectangle_project

end LeanProofs.IPRA.Algebra.FiniteFields
