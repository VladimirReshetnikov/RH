import IPRADerivations.Combinatorics.FiniteQuotients.TranslationLabelInjection

/-! # Encoding a compatible labeling among the tested keys

A label in an interval of size at most N is already a base-N
digit. The length-N code of a labeling on the table passes the
test whenever rows preserve and reflect equality of labels.
Consequently the label is constant on every computed class. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Probability.ProductPower (dg)
open BoundedInverse (boundedInto bounded_into_at subst_boundedInto)
open FiniteSetExponential (code code_lt ev_curry_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (f : PTm 2)
variable {N R x y a i j : PTm n}

def sameLabel (y i j : PTm n) := eqb (inst2 f i y) (inst2 f j y)

def preservesAt (N x y a i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    sameLabel f (Syn.shift y) (inst3 T (Syn.shift a) (Syn.shift i) (Syn.shift x))
      (inst3 T (Syn.shift a) (var 0) (Syn.shift x)) ≐
    sameLabel f (Syn.shift y) (Syn.shift i) (var 0))

def compatibleRow (N x y a : PTm n) :=
  rowBound T N x a ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    preservesAt T f (Syn.shift N) (Syn.shift x) (Syn.shift y) (Syn.shift a) (var 0))

def compatible (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    compatibleRow T f (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst sameLabel [subst_eqb,subst_inst2]
ipra_subst preservesAt [subst_sameLabel,subst_inst3]
ipra_subst compatibleRow [subst_rowBound,subst_preservesAt]
ipra_subst compatible [subst_compatibleRow]

theorem compatible_row (h : Γ ⊢[PRAAx] compatible T f N x y) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] compatibleRow T f N x y a := by
  ipra_elim h at a with [ha] using [compatible,subst_compatibleRow]

theorem compatible_bound (h : Γ ⊢[PRAAx] compatible T f N x y) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] rowBound T N x a :=
  (compatible_row T f h ha).andE₁

theorem compatible_at (h : Γ ⊢[PRAAx] compatible T f N x y) (ha : Γ ⊢[PRAAx] lt a N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] sameLabel f y (inst3 T a i x) (inst3 T a j x) ≐ sameLabel f y i j := by
  have r := (compatible_row T f h ha).andE₂
  ipra_elim r at i with [hi] using [subst_preservesAt]
    at j with [hj] using [preservesAt,subst_sameLabel,subst_inst3]

theorem read_code (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le R N)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dg N i (code f N N y) ≐ inst2 f i y :=
  ev_curry_of_lt f (Common.pos_of_one_le hN) hi
    (lt_of_lt_of_le (bounded_into_at f _ _ _ _ hf hi) hR)

private theorem read_pair (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le R N)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] agreement N (code f N N y) i j ≐ sameLabel f y i j :=
  Common.congrEqb (read_code f hN hR hf hi) (read_code f hN hR hf hj)

theorem valid_code (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le R N)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y) (h : Γ ⊢[PRAAx] compatible T f N x y) :
    Γ ⊢[PRAAx] valid T N x (code f N N y) := by
  unfold valid
  ipra_enter [ha] with [hN,hR,hf,h] using
    [subst_checkRow,FiniteSetExponential.code,subst_ap2,subst_pairT,subst_boundedInto,subst_compatible]
  unfold checkRow
  ipra_enter [hi] with [hN,hR,hf,h,ha] using
    [subst_row,FiniteSetExponential.code,subst_ap2,subst_pairT,subst_boundedInto,subst_compatible]
  unfold row
  ipra_enter [hj] with [hN,hR,hf,h,ha,hi] using
    [subst_agrees,FiniteSetExponential.code,subst_ap2,subst_pairT,subst_boundedInto,subst_compatible]
  have bound := compatible_bound T f h ha
  exact (read_pair f hN hR hf (rowBound_at T bound hi) (rowBound_at T bound hj)).eqTrans
    ((compatible_at T f h ha hi hj).eqTrans (read_pair f hN hR hf hi hj).eqSymm)

theorem refines_of_compatible (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le R N)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y) (h : Γ ⊢[PRAAx] compatible T f N x y) :
    Γ ⊢[PRAAx] refines T f N x y := by
  have test := valid_code T f hN hR hf h
  have small := code_lt f (Common.pos_of_one_le hN) N y
  unfold refines
  ipra_enter [hi] with [hN,hR,hf,test,small] using
    [subst_refinesAt,FiniteSetExponential.code,subst_ap2,subst_pairT,subst_boundedInto,subst_valid]
  unfold refinesAt
  ipra_enter [hj,same] with [hN,hR,hf,test,small,hi] using
    [subst_tableData,subst_inst3,subst_inst2,FiniteSetExponential.code,subst_ap2,subst_pairT,subst_boundedInto,subst_valid]
  have eq := digits_of_keys T hN test small same
  exact (read_code f hN hR hf hi).eqSymm.eqTrans (eq.eqTrans (read_code f hN hR hf hj))

#print axioms compatible_bound
#print axioms compatible_at
#print axioms read_code
#print axioms valid_code
#print axioms refines_of_compatible

end LeanProofs.IPRA.Combinatorics.TranslationLabels
