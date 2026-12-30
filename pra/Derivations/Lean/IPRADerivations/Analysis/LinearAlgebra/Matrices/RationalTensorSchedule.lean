import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTransportedTensor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepresentativeValues

/-! # Computing three lists from a tensor map

Store dimensions once in the parameter of the list. A term
gives the matrix A before fixing the first vector x, the
coefficients D and the input component i. Compute the map B,
the first matrix Q and the complete evaluation matrix F from
these data. -/

set_option autoImplicit false
set_option maxHeartbeats 3050000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorSchedule

open_ipra

open RationalMatrixAlgebra
open RationalRowProducts (actRows subst_actRows termActions)
open RationalTensorColumn (insert subst_insert first subst_first)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m r b c p d u y : PTm n}

def input (m r b c p d u y : PTm n) :=
  pairT (pairT (pairT m r) (pairT b c)) (pairT (pairT (pairT p d) u) y)

ipra_subst input [subst_pairT]

def raw (A : PTm 2) : PTm 2 := inst2 A (var 0) (sndT (sndT (var 1)))

def fixedMap (A X : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let m := fstT (fstT l)
  let r := sndT (fstT l)
  let b := fstT (sndT l)
  matMul (raw A) (insert (raw X) r b) m (r*b) b

def leftTable (X D I : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let r := sndT (fstT l)
  let b := fstT (sndT l)
  let c := sndT (sndT l)
  let p := fstT (fstT (fstT (sndT (var 1))))
  first (raw X) (raw D) c (raw I) r b p

def rightTable (X D I S : PTm 2) : PTm 2 :=
  let l := sndT (fstT (var 1))
  let a := fstT (sndT (var 1))
  actRows S (leftTable X D I) (sndT l * fstT l) (fstT (fstT a)) (sndT (fstT a)) (sndT a)

theorem raw_at (A : PTm 2) (t m r b c p d u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (raw A) t (input m r b c p d u y) ≐ inst2 A t y := by
  ipra_eval! [raw,input,subst_inst2]

theorem fixed_at (A X : PTm 2) (t m r b c p d u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (fixedMap A X) t (input m r b c p d u y) ≐
      matMul (inst2 A t y) (insert (inst2 X t y) r b) m (r*b) b := by
  ipra_eval! [fixedMap,raw,input,subst_matMul,subst_insert,subst_inst2,PTm.subst_mul]

theorem left_at (X D I : PTm 2) (t m r b c p d u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (leftTable X D I) t (input m r b c p d u y) ≐
      first (inst2 X t y) (inst2 D t y) c (inst2 I t y) r b p := by
  ipra_eval! [leftTable,raw,input,subst_first,subst_inst2]

theorem right_at (X D I S : PTm 2) (t m r b c p d u y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightTable X D I S) t (input m r b c p d u y) ≐
      actRows S (inst2 (leftTable X D I) t (input m r b c p d u y)) (c*b) p d u := by
  ipra_rw [left_at X D I t m r b c p d u y] using [subst_actRows]
  ipra_eval! [rightTable,input,subst_actRows,PTm.subst_mul]

theorem actions (X D I S : PTm 2) (N m r b c p d u y : PTm n) :
    Γ ⊢[PRAAx] termActions (leftTable X D I) S (rightTable X D I S) N (c*b) p d
      (input m r b c p d u y) u := by
  unfold termActions
  ipra_enter [_ht] using [subst_matEq,subst_inst2,subst_actRows,subst_input]
  exact matEq_of_eq (right_at X D I S _ _ _ _ _ _ _ _ _)

#print axioms raw_at
#print axioms fixed_at
#print axioms left_at
#print axioms right_at
#print axioms actions

end LeanProofs.IPRA.Analysis.RationalTensorSchedule
