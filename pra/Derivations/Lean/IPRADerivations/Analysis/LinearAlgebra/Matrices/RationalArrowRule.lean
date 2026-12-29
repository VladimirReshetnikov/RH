import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalArrowLists
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBoundedArrowCode

/-! # Testing the two coordinates of a reversible matrix arrow

A rule reads a move and a matrix-pair code separately. Reversal
changes the move and exchanges the matrices. Packing the coordinates
into a single natural number requires no positive lower bound on
the number of decorations at either endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 24400

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open LeanProofs.IPRA.BlockSum (qr_block)
open LeanProofs.IPRA.Combinatorics.DecoratedBijection
open LeanProofs.IPRA.Signum (sg)
open RationalBoundedArrowCode (swap subst_swap)

structure ArrowRule where
  width : PTm 2
  move : PTm 3
  test : PTm 3

namespace ArrowRule

variable (r : ArrowRule) {n : ℕ} {Γ : List (Fm PTm n)}
  {a k i j x B J D z : PTm n}

def exchange : PTm 3 := swap (var 1)

def flat : PTm 2 :=
  let b := inst2 r.width zero (var 1)
  inst3 r.test (quo (var 0) b) (rem (var 0) b) (var 1)

def side : Side where
  width := r.width
  move := r.move
  keep := r.flat
  decoration := exchange

theorem exchange_at (a k z : PTm n) :
    Γ ⊢[PRAAx] inst3 exchange a k z ≐ swap k := by
  ipra_eval! [exchange,subst_swap]

private theorem flat_raw (t z : PTm n) :
    Γ ⊢[PRAAx] inst2 r.flat t z ≐ inst3 r.test
      (quo t (inst2 r.width zero z)) (rem t (inst2 r.width zero z)) z := by
  ipra_eval! [flat,subst_inst3,subst_inst2,quo,rem]

theorem flat_at (a : PTm n) (w : Γ ⊢[PRAAx] inst2 r.width zero z ≐ B)
    (hk : Γ ⊢[PRAAx] lt k B) :
    Γ ⊢[PRAAx] inst2 r.flat (a*B+k) z ≐ inst3 r.test a k z := by
  have qr := qr_block (i := a) (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hk)) hk
  refine (r.flat_raw _ _).eqTrans ?_
  ipra_rw [w,qr.andE₁,qr.andE₂] using [subst_inst3,quo,rem,subst_inst2]

def returns (i j x a k J D : PTm n) :=
  let z := pairT i (pairT j x)
  let w := pairT j (pairT i x)
  let b := inst3 r.move a k z
  let l := swap k
  lt b J ⋏ lt l D ⋏ sg (inst3 r.test b l w) ≐ one ⋏
    inst3 r.move b l w ≐ a ⋏ swap l ≐ k

ipra_subst returns [subst_pairT,subst_inst3,subst_swap,sg]

theorem image_of_returns (B : PTm n)
    (wd : Γ ⊢[PRAAx] inst2 r.width zero (pairT j (pairT i x)) ≐ D)
    (h : Γ ⊢[PRAAx] r.returns i j x a k J D) :
    Γ ⊢[PRAAx] image r.side (opposite r.side) B J D a k (pairT i (pairT j x)) := by
  dsimp only [returns] at h
  ipra_obtain ⟨hb,hl,on,back,ret⟩ := h
  dsimp only [image,side,opposite]
  ipra_rw [exchange_at a k _] using [subst_inst2,subst_encode,sg]
  refine .andI hb (.andI hl (.andI ?_ ?_))
  · exact (Common.congrSg ((swapEnds₂_at r.flat _ i j x).eqTrans (r.flat_at _ wd hl))).eqTrans on
  · dsimp only [encode]
    exact congrAdd (congrMul ((swapEnds₃_at r.move _ _ i j x).eqTrans back) (.eqRefl B))
      ((swapEnds₃_at exchange _ _ i j x).eqTrans ((exchange_at _ _ _).eqTrans ret))

def turn (i j x a k J D : PTm n) :=
  sg (inst3 r.test a k (pairT i (pairT j x))) ≐ one ⟶ r.returns i j x a k J D

ipra_subst turn [subst_inst3,subst_pairT,subst_returns,sg]

theorem reverse_move (wb : Γ ⊢[PRAAx] inst2 r.width zero (pairT i (pairT j x)) ≐ B)
    (wd : Γ ⊢[PRAAx] inst2 r.width zero (pairT j (pairT i x)) ≐ D)
    (t : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift B) ⟶ r.turn (Syn.shift i) (Syn.shift j)
      (Syn.shift x) (Syn.shift a) (var 0) (Syn.shift J) (Syn.shift D))) :
    Γ ⊢[PRAAx] reverseMove r.side (opposite r.side) B J D a (pairT i (pairT j x)) := by
  unfold reverseMove
  ipra_enter [hk,on] with [wb,wd] using [subst_image,subst_inst2,subst_pairT,sg]
  refine r.image_of_returns _ wd ?_
  exact (t.allOpen.wk2.impE hk).impE ((Common.congrSg (r.flat_at _ wb hk)).eqSymm.eqTrans on)

#print axioms exchange_at
#print axioms flat_at
#print axioms image_of_returns
#print axioms reverse_move

end ArrowRule

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
