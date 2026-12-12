import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCodeExt
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRawStep

/-! Compute the label program on descending lattice tables.

The quotient is the class index obtained by looking up the slot
of the raw marked complement. The remainder is the packed code of
its oriented reverse rows. Both the degree and the tag read the
prime at the previous stage and the number of places from the
external input. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassNeighbors (degree subst_degree)
open SpreadNeighborAtlas (record owner mark orientation label subst_record)
open SpreadNeighborCodeExt (localBasis localCode subst_localCode packed_eq)
open SpreadNeighborBasisChange (Basis)
open SpreadNeighborFiniteAtlas (family)
open SpreadNeighborRepresentative (tag)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def placesDegree (split places : PTm 1) : PTm 1 :=
  let z := inst1 previous (var 0)
  degree (inst1 split z) (fstT z) (inst1 places (sndT (var 0)))

def reverseKey (H : Basis) (C : PTm 2) (split places : PTm 1) (o m r y : PTm n) :=
  let z := inst1 previous y
  let p := inst1 split z
  let i := fstT z
  let a := inst1 places (sndT y)
  degree p i a * inst2 C m (pairT o y) + localCode (localBasis H) p i a (record o m r) y

def reverseLabel (H : Basis) (C : PTm 2) (split places : PTm 1) : PTm 2 :=
  let u := sndT (var 1)
  reverseKey H C split places (fstT u) (fstT (var 1)) (var 0) (sndT u)

def labeled (A : Program) (seed split places : PTm 1) : Program :=
  {A with
    labels := placesDegree split places
    base := {A.base with
      change := localBasis A.base.change
      atlas := {A.base.atlas with
        label := reverseLabel A.base.change (A.sized seed).redirect split places}}}

ipra_subst reverseKey [subst_degree,subst_record,subst_localCode,subst_inst1]

theorem places_degree (split places : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (placesDegree split places) (pairT (succ i) x) ≐
      degree (inst1 split (pairT i x)) i (inst1 places x) := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT (succ i) x] (placesDegree split places) ≐ _
  simp only [placesDegree,subst_degree,subst_inst1,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero]
  ipra_rw [previous_at,fst_pair,snd_pair] using [subst_degree,subst_inst1]

theorem label_read (H : Basis) (C : PTm 2) (split places : PTm 1) (d i x : PTm n) :
    let y := pairT (succ i) x
    let p := inst1 split (pairT i x)
    let a := inst1 places x
    Γ ⊢[PRAAx] inst2 (reverseLabel H C split places) (orientation d) (pairT (mark d) (pairT (owner d) y)) ≐
      degree p i a * inst2 (assignment C) d y + localCode (localBasis H) p i a d y := by
  intro y p a
  rw [assign_at]
  have read : Γ ⊢[PRAAx] inst2 (reverseLabel H C split places) (orientation d)
      (pairT (mark d) (pairT (owner d) y)) ≐ reverseKey H C split places (owner d) (mark d) (orientation d) y := by
    change Γ ⊢[PRAAx] Syn.subst ![orientation d,pairT (mark d) (pairT (owner d) y)]
      (reverseLabel H C split places) ≐ _
    simp only [reverseLabel,subst_reverseKey,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_rw* [fst_pair,snd_pair] using [subst_reverseKey]
  refine read.eqTrans ?_
  simp only [reverseKey,y,p,a]
  ipra_rw [previous_at,fst_pair,snd_pair] using [subst_degree,subst_localCode,subst_inst1]
  exact congrAdd (.eqRefl _) (packed_eq H _ _ _ _ _)

theorem labeled_at (A : Program) (seed split places : PTm 1) (d i x : PTm n) :
    let B := A.labeled seed split places
    let T := (B.descend seed).install.finalTables
    let y := pairT (succ i) x
    let p := inst1 split (pairT i x)
    let a := inst1 places x
    Γ ⊢[PRAAx] label T.atlas d y ≐ tag (family T) p i a d y :=
  label_read A.base.change (A.sized seed).redirect split places d i x

#print axioms labeled_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
