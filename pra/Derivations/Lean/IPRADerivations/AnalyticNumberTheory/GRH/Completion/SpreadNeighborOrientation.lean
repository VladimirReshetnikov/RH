import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassOrbit

/-!
# Oriented reverse labels

A complement isometry identifies the neighbor of a marked lattice
with a fixed representative. Changing this isometry by a complement
automorphism may change the reverse submodule in the representative.
A single label chosen for each mark therefore need not allow all
complement automorphisms as transports with that label.

Here C.tag and C.forward take the orientation as their first input.
W gives the weight s of the complement, before its label is known.
When a complement has order a we take s·a=K for a common K. The
expanded table has K copies P=K·mark+s·α+δ of each mark. It reads the
label in orientation α. The extra transport index β<a takes the
place of α in the image block, using the slot arithmetic in
SpreadNeighborSlots. Both sides of the eventual orbit bound acquire
exactly the same factor K.

This construction needs a reverse isometry for each oriented mark.
The hypotheses about those isometries are separated from the slot
arithmetic and do not require the labels to be invariant under a
complement automorphism.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrientation

open_ipra
open SpreadMassOrbit (Classes)
open SpreadNeighborSlots (mark action send recover subst_mark subst_action subst_send subst_recover)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def raw (A : PTm 2) : PTm 2 := inst2 A (var 0) (sndT (var 1))

def times (A : PTm 2) : PTm 2 := fstT (var 1)*inst2 A (var 0) (sndT (var 1))

def labelAt (C : Classes) (W : PTm 2) (P t K x : PTm n) :=
  let y := pairT t x
  let p := mark K P
  inst2 C.tag (action K P (inst2 W p y)) (pairT p y)

def forwardAt (C : Classes) (b P j t K x : PTm n) :=
  let s := inst2 C.source j x
  let g := inst2 C.forward (action K P s) (pairT (mark K P) (pairT j (pairT t x)))
  send K P s (inst2 C.sourceOrder j x) b g

def backAt (C : Classes) (code j t K x : PTm n) :=
  recover K (inst2 C.source j x) (inst2 C.sourceOrder j x) code
    (inst2 C.back (quo code K) (pairT j (pairT t x)))

def labels (C : Classes) (W : PTm 2) : PTm 2 :=
  labelAt C W (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def forward (C : Classes) : PTm 2 :=
  forwardAt C (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1)))))

def back (C : Classes) : PTm 2 :=
  backAt C (var 0) (fstT (var 1)) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))

def expand (C : Classes) (W : PTm 2) : Classes where
  source := times C.source
  ambient := raw C.ambient
  sourceOrder := raw C.sourceOrder
  ambientOrder := times C.ambientOrder
  marks := times C.marks
  owner := raw C.owner
  tag := labels C W
  forward := forward C
  back := back C

ipra_subst labelAt [subst_action,subst_mark]
ipra_subst forwardAt [subst_send,subst_mark,subst_action]
ipra_subst backAt [subst_recover]

theorem raw_at (A : PTm 2) (i K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (raw A) i (pairT K x) ≐ inst2 A i x := by
  ipra_eval [raw]
  exact congrInst2 A (.eqRefl _) (snd_pair K x)

theorem times_at (A : PTm 2) (i K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (times A) i (pairT K x) ≐ K*inst2 A i x := by
  ipra_eval [times]
  exact congrMul (.eqRefl _) (congrInst2 A (.eqRefl _) (snd_pair K x))

theorem labels_at (C : Classes) (W : PTm 2) (P t K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (labels C W) P (pairT t (pairT K x)) ≐ labelAt C W P t K x := by
  ipra_eval [labels,subst_labelAt]

theorem forward_at (C : Classes) (b P j t K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (forward C) b (pairT P (pairT j (pairT t (pairT K x)))) ≐
      forwardAt C b P j t K x := by
  ipra_eval [forward,subst_forwardAt]

theorem back_at (C : Classes) (code j t K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (back C) code (pairT j (pairT t (pairT K x))) ≐ backAt C code j t K x := by
  ipra_eval [back,subst_backAt]

#print axioms labels_at
#print axioms forward_at
#print axioms back_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrientation
