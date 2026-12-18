import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeScalarSummand
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeCodeProduct
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTuple

/-! # Packing the restrictions to a list of scalar summands

The tuple is computed from the integral change of frame and the
basis and projection at each selected place. Its validity follows
from the action and inverse tests on the ambient matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded (size subst_size)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalIntegralBlocks (integerRect subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a d f h J X B P W l : PTm n}

def summands (J B P W p a d h f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    scalarSummand (Syn.shift J) (entry (Syn.shift B) (var 0)) (entry (Syn.shift P) (var 0))
      (entry (Syn.shift W) (var 0)) (Syn.shift p) (Syn.shift a) (Syn.shift d) (Syn.shift h))

def coordinates (B P p a d f : PTm n) :=
  pairT (pairT p (pairT a d)) (pairT f (pairT B P))

private def slot : PTm 2 :=
  let X := fstT (var 1)
  let u := sndT (var 1)
  let p := fstT (fstT u)
  let a := fstT (sndT (fstT u))
  let d := sndT (sndT (fstT u))
  let B := fstT (sndT (sndT u))
  let P := sndT (sndT (sndT u))
  rectKey (restrictTo (entry B (var 0)) (entry P (var 0)) X a d) d d p

def restrictedTuple (B P X p a d f : PTm n) :=
  packed slot f (pairT X (coordinates B P p a d f)) (size p d)

def restrictionMap : PTm 2 :=
  let p := fstT (fstT (var 1))
  let a := fstT (sndT (fstT (var 1)))
  let d := sndT (sndT (fstT (var 1)))
  let f := fstT (sndT (var 1))
  packed slot f (pairT (readRect p a a (var 0)) (var 1)) (size p d)

ipra_subst summands [Syn.subst_shift,Syn.shift_subst,subst_scalarSummand,subst_entry]
ipra_subst coordinates
ipra_subst restrictedTuple [subst_packed,subst_coordinates,subst_size]

theorem summands_at (s : Γ ⊢[PRAAx] summands J B P W p a d h f) (hl : Γ ⊢[PRAAx] lt l f) :
    Γ ⊢[PRAAx] scalarSummand J (entry B l) (entry P l) (entry W l) p a d h := by
  ipra_elim s at l with [hl] using [summands,subst_scalarSummand,subst_entry]

theorem restrictionMap_at (B P p a d f i : PTm n) :
    Γ ⊢[PRAAx] inst2 restrictionMap i (coordinates B P p a d f) ≐
      restrictedTuple B P (readRect p a a i) p a d f := by
  ipra_eval [restrictionMap,restrictedTuple,coordinates,subst_readRect,subst_packed,subst_size]

private theorem slot_at (B P X p a d f l : PTm n) :
    Γ ⊢[PRAAx] inst2 slot l (pairT X (coordinates B P p a d f)) ≐
      rectKey (restrictTo (entry B l) (entry P l) X a d) d d p := by
  ipra_eval [slot,coordinates,subst_rectKey,subst_restrictTo,subst_entry]

private theorem slot_lt (B P X a d f : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift f) ⟶
      lt (inst2 slot (var 0) (Syn.shift (pairT X (coordinates B P p a d f)))) (Syn.shift (size p d))) := by
  ipra_enter [_hl] with [hp] using [subst_coordinates,subst_size]
  exact lt_congr (slot_at _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (rectKey_lt _ _ _ hp)

theorem restrictedTuple_get (B P X a d : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hl : Γ ⊢[PRAAx] lt l f) :
    Γ ⊢[PRAAx] Tuple.get p d (restrictedTuple B P X p a d f) l ≐
      rectKey (restrictTo (entry B l) (entry P l) X a d) d d p :=
  (packed_digit _ _ _ _ _ (slot_lt B P X a d f hp) hl).eqTrans (slot_at _ _ _ _ _ _ _ _)

theorem restrictedTuple_valid (hp : Γ ⊢[PRAAx] le two p)
    (j : Γ ⊢[PRAAx] integerRect J a (a*h)) (x : Γ ⊢[PRAAx] integerRect X a a)
    (s : Γ ⊢[PRAAx] summands J B P W p a d h f) (unit : Γ ⊢[PRAAx] unitAt X p a)
    (comm : Γ ⊢[PRAAx] preservesAction J X p a h) :
    Γ ⊢[PRAAx] Tuple.valid p d f (restrictedTuple B P X p a d f) := by
  have pos := le_trans Common.one_le_two hp
  refine .andI (packed_lt _ _ _ _ (slot_lt B P X a d f pos)) ?_
  ipra_enter [hl] with [hp,pos,j,x,s,unit,comm] using [subst_integerRect,subst_summands,subst_unitAt,
    subst_preservesAction,subst_isUnit,Tuple.subst_get,subst_restrictedTuple]
  have slot := summands_at s hl
  ipra_rw [restrictedTuple_get _ _ _ _ _ pos hl] using [subst_isUnit]
  exact rectKey_coded_unit hp (restrict_integer slot.andE₁ x)
    (restrict_unit pos slot.andE₁ x (commutes_summand pos j x slot comm) unit)

#print axioms restrictedTuple_valid

end LeanProofs.IPRA.Analysis.RationalLatticeBox
