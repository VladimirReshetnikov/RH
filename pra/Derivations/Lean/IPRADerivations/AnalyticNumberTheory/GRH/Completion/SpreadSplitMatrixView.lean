import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlockSum

/-! Represent a matrix stored in block order. The two axes can
be read independently, since the change of coordinates uses
a chain row but an original column. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def address (chain : Bool) (r k i : PTm n) := if chain then toBlock r k i else i

theorem subst_address {m : ℕ} (σ : Fin n → PTm m) (chain : Bool) (r k i : PTm n) :
    Syn.subst σ (address chain r k i) =
      address chain (Syn.subst σ r) (Syn.subst σ k) (Syn.subst σ i) := by
  cases chain <;> simp only [address,subst_toBlock,Bool.false_eq_true,ite_true,ite_false]

theorem address_lt (a : Bool) (r k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (dimension r k)) :
    Γ ⊢[PRAAx] lt (address a r k i) (dimension r k) := by
  cases a
  · exact hi
  · exact (to_block _ _ _ hi).andE₁

def readRow (A : PTm 3) (b : Bool) (p r k l z m i x : PTm n) :=
  Fm.all (lt (var 0) (dimension (Syn.shift r) (Syn.shift k)) ⟶
    inst3 A (Syn.shift i) (var 0) (Syn.shift z) ≐
    cell (Syn.shift p) (dimension (Syn.shift r) (Syn.shift k)) (Syn.shift m) (Syn.shift l)
      (Syn.shift x) (address b (Syn.shift r) (Syn.shift k) (var 0)))

def view (A : PTm 3) (a b : Bool) (p r k l z m : PTm n) :=
  Fm.all (lt (var 0) (dimension (Syn.shift r) (Syn.shift k)) ⟶
    readRow A b (Syn.shift p) (Syn.shift r) (Syn.shift k) (Syn.shift l) (Syn.shift z) (Syn.shift m)
      (var 0) (address a (Syn.shift r) (Syn.shift k) (var 0)))

ipra_subst readRow [subst_address,Syn.subst_shift,Syn.shift_subst,subst_inst3]
ipra_subst view [subst_address,Syn.subst_shift,Syn.shift_subst]

theorem view_at (A : PTm 3) (a b : Bool) (p r k l z m i j : PTm n)
    (h : Γ ⊢[PRAAx] view A a b p r k l z m)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] inst3 A i j z ≐ cell p (dimension r k) m l (address a r k i) (address b r k j) := by
  have row : Γ ⊢[PRAAx] readRow A b p r k l z m i (address a r k i) := by
    ipra_elim h at i with [hi] using [view,subst_dimension,subst_readRow,subst_address]
  ipra_elim row at j with [hj] using [readRow,subst_dimension,subst_inst3,subst_cell,subst_address]

theorem coord_view (p r k s d l v a : PTm n) :
    let z := key p r k s d l v
    Γ ⊢[PRAAx] view coordTable true false p r k l (pairT a z) (inverseAt p (dimension r k) s z a) := by
  dsimp only [view,readRow]
  ipra_enter [_hi,_hj] using [subst_key,subst_dimension,subst_inst3,subst_cell,subst_inverseAt,subst_address]
  exact coord_entry _ _ _ _ _ _ _ _ _ _

theorem turn_view (V : PTm 2) (U : PTm 3) (p r k s d l v a : PTm n) :
    let z := key p r k s d l v
    Γ ⊢[PRAAx] view (turnTable V U) true true p r k l (pairT a z) (turn V U p (dimension r k) s z a) := by
  dsimp only [view,readRow]
  ipra_enter [_hi,_hj] using [subst_key,subst_dimension,subst_inst3,subst_cell,subst_turn,subst_address]
  exact turn_entry _ _ _ _ _ _ _ _ _ _ _ _

#print axioms view_at
#print axioms coord_view
#print axioms turn_view

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
