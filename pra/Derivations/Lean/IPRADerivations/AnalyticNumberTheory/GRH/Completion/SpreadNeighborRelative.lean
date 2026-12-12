import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAnchor

/-! Relative marked isometries. Charts over the same label must
have the same ambient class. The relative isometry to a fixed chart
is a member of its ambient group and determines the mark and
orientation. These geometric implications replace the owner and
inverse programs in the counting input. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRelative

open_ipra
open SpreadNeighborAtlas
open SpreadNeighborAnchor (anchor motion recover subst_anchor subst_motion subst_recover)
open SpreadMassOrbit (Classes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relative (A : Atlas) (d e x : PTm n) := inst2 A.relative d (pairT e x)

def sameMark (d c : PTm n) := pairT (mark d) (orientation d) ≐ pairT (mark c) (orientation c)

def compares (A : Atlas) (d e x : PTm n) :=
  (owner e ≐ owner d) ⋏ lt (relative A d e x) (inst2 A.ambientOrder (owner d) x) ⋏
    Fm.all (live A (var 0) (Syn.shift x) ⟶
      (label A (var 0) (Syn.shift x) ≐ label A (Syn.shift d) (Syn.shift x)) ⟶
      (relative A (var 0) (Syn.shift e) (Syn.shift x) ≐
        relative A (Syn.shift d) (Syn.shift e) (Syn.shift x)) ⟶ sameMark (var 0) (Syn.shift d))

def coherent (A : Atlas) (d x : PTm n) :=
  Fm.all (live A (var 0) (Syn.shift x) ⟶
    (label A (var 0) (Syn.shift x) ≐ label A (Syn.shift d) (Syn.shift x)) ⟶
    compares A (Syn.shift d) (var 0) (Syn.shift x))

def own (A : Atlas) : PTm 2 := owner (anchor A (var 0) (var 1))

def forward (A : Atlas) : PTm 2 :=
  let p := fstT (var 1)
  let tx := sndT (sndT (var 1))
  motion A (record (fstT tx) p (var 0)) (sndT tx)

def reverse (A : Atlas) (g j x : PTm n) :=
  let d := recover A g j x
  pairT (mark d) (orientation d)

def back (A : Atlas) : PTm 2 :=
  reverse A (var 0) (fstT (var 1)) (sndT (sndT (var 1)))

def table (A : Atlas) : Classes where
  source := A.source
  sourceOrder := A.sourceOrder
  ambient := A.ambient
  ambientOrder := A.ambientOrder
  marks := A.marks
  tag := A.label
  owner := own A
  forward := forward A
  back := back A

ipra_subst relative
ipra_subst sameMark [subst_mark,subst_orientation]
ipra_subst compares [Syn.subst_shift,Syn.shift_subst,subst_owner,subst_relative,subst_label,
  subst_live,subst_sameMark]
ipra_subst coherent [Syn.subst_shift,Syn.shift_subst,subst_label,subst_live,subst_compares]
ipra_subst reverse [subst_recover,subst_mark,subst_orientation]

theorem own_at (A : Atlas) (j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (own A) j x ≐ owner (anchor A j x) := by
  ipra_eval [own,subst_owner,subst_anchor]

theorem forward_at (A : Atlas) (r p j t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (forward A) r (pairT p (pairT j (pairT t x))) ≐
      motion A (record t p r) x := by
  ipra_eval [forward,subst_motion,subst_record]

theorem back_at (A : Atlas) (g j t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (back A) g (pairT j (pairT t x)) ≐ reverse A g j x := by
  ipra_eval [back,subst_reverse]

theorem at_anchor (A : Atlas) (d x : PTm n)
    (h : Γ ⊢[PRAAx] live A d x) (hd : Γ ⊢[PRAAx] lt d (bound A x))
    (c : Γ ⊢[PRAAx] coherent A d x) :
    Γ ⊢[PRAAx] compares A d (anchor A (label A d x) x) x := by
  have e := SpreadNeighborAnchor.first A d x h hd
  ipra_elim c at (anchor A (label A d x) x) with [e.andE₁,e.andE₂]
    using [coherent,subst_compares,subst_live,subst_label]

theorem undo (A : Atlas) (d x : PTm n)
    (h : Γ ⊢[PRAAx] live A d x) (hd : Γ ⊢[PRAAx] lt d (bound A x))
    (c : Γ ⊢[PRAAx] coherent A d x) :
    Γ ⊢[PRAAx] reverse A (motion A d x) (label A d x) x ≐ pairT (mark d) (orientation d) := by
  have all := (at_anchor A d x h hd c).andE₂.andE₂
  let u := recover A (motion A d x) (label A d x) x
  have read := SpreadNeighborAnchor.second A d x h hd
  have e := read.andE₂.andE₁
  have g := read.andE₂.andE₂
  unfold motion at g
  have m : Γ ⊢[PRAAx] relative A u (anchor A (label A d x) x) x ≐
      relative A d (anchor A (label A d x) x) x := by
    unfold relative
    exact (congrInst2 A.relative (.eqRefl u) (congrPairT (show Γ ⊢[PRAAx]
      anchor A (label A d x) x ≐ anchor A (label A u x) x from by ipra_rw [e] using [subst_anchor])
      (.eqRefl _))).eqTrans g
  change Γ ⊢[PRAAx] sameMark u d
  ipra_elim all at u with [read.andE₁,e,m] using [subst_live,subst_label,subst_relative,subst_sameMark]

#print axioms undo

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRelative
