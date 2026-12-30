import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotRotation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleClassDiagonals

/-! # The marked regular trace as a class function

Freeze all coordinates except the marked tuple. Rotating
products gives the centrality condition for a table of translates.
No diagonalization of the test is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalProjectedEnergy (preserves subst_preserves)
open RationalProjectedEnergy.Regular (Span shiftedTrace subst_shiftedTrace)
open RationalTranslatedRank (central centralRow)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t l X : PTm n}

def slotArgs (q p d f j r t l X : PTm n) :=
  pairT (pairT (pairT q p) (pairT d f)) (pairT (pairT j r) (pairT t (pairT l X)))

def slotCharacter : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let e := sndT (sndT (var 1))
  let idx := fixedIndex (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT e) (var 0)
  shiftedTrace (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT e)) (sndT (sndT e)) idx

ipra_subst slotArgs [subst_pairT]

theorem slotCharacter_at (q p d f j r t l X i : PTm n) :
    Γ ⊢[PRAAx] inst2 slotCharacter i (slotArgs q p d f j r t l X) ≐
      shiftedTrace q p d f l X (fixedIndex q p d f j r t i) := by
  ipra_eval! [slotCharacter,slotArgs,subst_shiftedTrace,subst_fixedIndex]

theorem slotCharacter_central (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (op : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] preserves Span.columnActions X N (l*N) (RationalProjectedEnergy.Regular.data l N (Simultaneous.args q p d f))) :
    Γ ⊢[PRAAx] central slotCharacter (Tuple.total q d one) (Tuple.args q d one)
      (slotArgs q p d f j r t l X) := by
  dsimp only [central,centralRow] at op ⊢
  ipra_enter [hi,hh] with [hq,hp,hj,hr,ht,op] using [subst_preserves,RationalProjectedEnergy.Regular.subst_data,subst_ap2,
    PTm.subst_monus,Tuple.subst_total,Tuple.subst_args,Simultaneous.subst_total,Simultaneous.subst_args,
    subst_inst2,subst_rationalEq,subst_slotArgs,subst_pairT]
  ipra_rw* [slotCharacter_at] using [subst_rationalEq]
  exact rationalEq_of_eq (shiftedTrace_rotate hq hp hj hr ht hi hh op)

#print axioms slotCharacter_at
#print axioms slotCharacter_central

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
