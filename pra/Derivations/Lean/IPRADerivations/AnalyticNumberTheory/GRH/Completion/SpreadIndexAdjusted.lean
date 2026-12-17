import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCompressed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTraceResidue

/-! # Insert a prescribed volume in a short polynomial stack

After reducing both stacks modulo the field equation, the first
column of the right stack can absorb the full volume factor. Reduce
that stack a second time to restore the required width. This argument
allows a nonconstant or zero volume and uses no division. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (values_length)
open GaussianRationalHorner (evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalPolynomialDiagonal (first_column)
open RationalScalarRows (resize resize_evaluation)
open TerminalCorrectedGram (Data)
open TerminalIndexResidues (entries line gram_actions)
open TerminalIndexSplit (raw changed gramPolynomial multiplies paired rightChange
  right_tables table_determinants volume_of_product)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (refl compose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def volumeTable (Z m d l : PTm n) :=
  RationalPolynomialDiagonal.diagonal (resize Z m d) d one l

ipra_subst volumeTable

theorem volume_table (Z m d l z : PTm n) (hd : Γ ⊢[PRAAx] le m (succ d))
    (hl : Γ ⊢[PRAAx] le one l) :
    Γ ⊢[PRAAx] evaluate (raw (volumeTable Z m d l) l d) z ≐ evaluate (scalarRows Z m) z :=
  (first_column _ _ _ _ hl).eqTrans (resize_evaluation _ _ _ _ hd)

private theorem with_volume (A Z B m d l : PTm n) (hd : Γ ⊢[PRAAx] le m (succ d))
    (hl : Γ ⊢[PRAAx] le one l)
    (e : Γ ⊢[PRAAx] multiplies A (raw (volumeTable Z m d l) l d) B) :
    Γ ⊢[PRAAx] multiplies A (scalarRows Z m) B := by
  unfold multiplies at e ⊢
  ipra_enter with [hd,hl]
  have h := volume_table (Syn.shift Z) _ _ _ (var 0) hd hl
  refine (qmul_congr (.eqRefl _) h.eqSymm).eqTrans ?_
  simpa only [Syn.shift,TerminalIndexSplit.subst_raw,subst_volumeTable] using e.allOpen

def adjusted (a : Data n) (Q d : PTm n) :=
  right Q (volumeTable a.Z a.degree d a.columnCount) d a.rowCount a.columnCount

theorem adjusted_volume (a : Data n) (P Q d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hl : Γ ⊢[PRAAx] le one a.columnCount) :
    Γ ⊢[PRAAx] paired a.F (changed a (pad P d a.rowCount a.columnCount) (adjusted a Q d)).D
      (twisted a P Q d).D a.Z a.degree := by
  let V := volumeTable a.Z a.degree d a.columnCount
  let U := pad P d a.rowCount a.columnCount
  have e : Γ ⊢[PRAAx] rightChange (pad Q d a.rowCount a.columnCount) (adjusted a Q d)
      a.entryDegree a.rowCount a.columnCount V d := by
    ipra_rw [hw]
    exact right_change _ _ _ _ _
  have h := table_determinants _ _ _ _ _ _ _ (right_tables U _ _ _ _ _ _ _ e)
  exact volume_of_product (twisted a P Q d) U (adjusted a Q d) (scalarRows a.Z a.degree)
    (pred a.degree) hm ((values_length _ _ _).eqTrans (Common.pos_of_one_le hm))
    (trace_residue a.F a.degree a.volume hm) (with_volume _ _ _ _ _ _ hd hl h)

private theorem self_entries (F m A d h k : PTm n) :
    Γ ⊢[PRAAx] entries F m A A d h k := by
  unfold entries line
  ipra_enter [hi,hj]
  exact .eqRefl _

theorem adjusted_short (a : Data n) (P Q d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hl : Γ ⊢[PRAAx] le one a.columnCount) :
    Γ ⊢[PRAAx] paired a.F (twisted a P (shortened a (adjusted a Q d) d) d).D
      (twisted a P Q d).D a.Z a.degree := by
  let U := pad P d a.rowCount a.columnCount
  let T := adjusted a Q d
  have e := gram_actions a U (pad (shortened a T d) d a.rowCount a.columnCount) U T hm
    (self_entries _ _ _ _ _ _) (compressed_entries _ _ _ _ _ _ _ hm hd hw)
  exact TerminalIndexedMatrix.trans e (adjusted_volume a P Q d hm hd hw hl)

def adjustedRight (a : Data n) (d : PTm n) :=
  shortened a (adjusted a (shortened a a.right d) d) d

theorem prescribed_volume (a : Data n) (d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (hl : Γ ⊢[PRAAx] le one a.columnCount) :
    Γ ⊢[PRAAx] paired a.F (twisted a (shortened a a.left d) (adjustedRight a d) d).D a.D a.Z a.degree := by
  have e := compressed_action a a.left a.right d hm hd hw
  have f := adjusted_short a (shortened a a.left d) (shortened a a.right d) d hm hd hw hl
  exact TerminalIndexedMatrix.trans f (compose e (refl (action a.F a.Z a.degree) a.degree))

#print axioms prescribed_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
