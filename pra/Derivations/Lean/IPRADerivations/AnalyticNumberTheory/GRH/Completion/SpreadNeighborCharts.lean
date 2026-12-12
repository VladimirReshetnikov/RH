import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrientation

/-! The geometric input for the orientation count. For each mark p
and each orientation r, the transported reverse submodule determines
a label j. It must determine the original ambient class, and the
ambient transport indexed by g must recover (p,r) for this j.
No claim is made here that the lattice charts have been constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCharts

open_ipra
open SpreadMassOrbit (Classes)
open SpreadNeighborSlots (mark action subst_mark subst_action)
open SpreadNeighborOrientation (labelAt subst_labelAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orders (C : Classes) (J K x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    le one (inst2 C.sourceOrder (var 0) (Syn.shift x)) ⋏
    inst2 C.source (var 0) (Syn.shift x)*inst2 C.sourceOrder (var 0) (Syn.shift x) ≐ Syn.shift K)

def chart (C : Classes) (W : PTm 2) (p r j t x : PTm n) :=
  let y := pairT t x
  let z := pairT j y
  let g := inst2 C.forward r (pairT p z)
  (inst2 W p y ≐ inst2 C.source j x) ⋏ (inst2 C.owner j x ≐ t) ⋏
    lt g (inst2 C.ambientOrder t x) ⋏ (inst2 C.back g z ≐ pairT p r)

def assigned (C : Classes) (W : PTm 2) (p r t J x : PTm n) :=
  let j := inst2 C.tag r (pairT p (pairT t x))
  lt j J ⋏ chart C W p r j t x

def orientations (C : Classes) (W : PTm 2) (p t J K x : PTm n) :=
  let s := inst2 W p (pairT t x)
  le one s ⋏ Fm.all (lt (inst2 W (Syn.shift p) (pairT (Syn.shift t) (Syn.shift x))*var 0) (Syn.shift K) ⟶
    assigned C W (Syn.shift p) (var 0) (Syn.shift t) (Syn.shift J) (Syn.shift x))

def marks (C : Classes) (W : PTm 2) (t J K x : PTm n) :=
  Fm.all (lt (var 0) (inst2 C.marks (Syn.shift t) (Syn.shift x)) ⟶
    orientations C W (var 0) (Syn.shift t) (Syn.shift J) (Syn.shift K) (Syn.shift x))

def ready (C : Classes) (W : PTm 2) (N J K x : PTm n) :=
  orders C J K x ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    (inst2 C.ambient (var 0) (Syn.shift x)*inst2 C.ambientOrder (var 0) (Syn.shift x) ≐ Syn.shift K) ⋏
    marks C W (var 0) (Syn.shift J) (Syn.shift K) (Syn.shift x))

ipra_subst orders [Syn.subst_shift,Syn.shift_subst]
ipra_subst chart
ipra_subst assigned [subst_chart]
ipra_subst orientations [Syn.subst_shift,Syn.shift_subst,subst_assigned]
ipra_subst marks [Syn.subst_shift,Syn.shift_subst,subst_orientations]
ipra_subst ready [Syn.subst_shift,Syn.shift_subst,subst_orders,subst_marks]

theorem row (C : Classes) (W : PTm 2) (t N J K x : PTm n)
    (h : Γ ⊢[PRAAx] ready C W N J K x) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] (inst2 C.ambient t x * inst2 C.ambientOrder t x ≐ K) ⋏ marks C W t J K x := by
  have rows := h.andE₂
  ipra_elim rows at t with [ht] using [subst_marks]

theorem source (C : Classes) (J K x j : PTm n)
    (h : Γ ⊢[PRAAx] orders C J K x) (hj : Γ ⊢[PRAAx] lt j J) :
    Γ ⊢[PRAAx] le one (inst2 C.sourceOrder j x) ⋏ inst2 C.source j x*inst2 C.sourceOrder j x ≐ K := by
  ipra_elim h at j with [hj] using [orders]

theorem live (C : Classes) (W : PTm 2) (P t J K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] marks C W t J K x)
    (hP : Γ ⊢[PRAAx] lt P (K*inst2 C.marks t x)) :
    let p := mark K P
    let s := inst2 W p (pairT t x)
    Γ ⊢[PRAAx] le one s ⋏ assigned C W p (action K P s) t J x := by
  intro p s
  have hp := SpreadNeighborSlots.mark_lt hK hP
  have all : Γ ⊢[PRAAx] orientations C W p t J K x := by
    ipra_elim h at p with [hp] using [marks,subst_orientations]
  have active := SpreadNeighborSlots.active (P := P) hK all.andE₁
  refine .andI all.andE₁ ?_
  have values := all.andE₂
  ipra_elim values at (action K P s) with [active] using [subst_assigned]

theorem selected (C : Classes) (W : PTm 2) (P j t J K x : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] marks C W t J K x)
    (hP : Γ ⊢[PRAAx] lt P (K*inst2 C.marks t x)) (e : Γ ⊢[PRAAx] labelAt C W P t K x ≐ j) :
    let s := inst2 C.source j x
    Γ ⊢[PRAAx] le one s ⋏ chart C W (mark K P) (action K P s) j t x := by
  intro s
  have read := live C W P t J K x hK h hP
  have r := read.andE₂.andE₂
  unfold labelAt at e
  ipra_rw [e] at r using [subst_chart]
  have width := r.andE₁
  ipra_rw [width] at r using [subst_chart,subst_action]
  exact .andI (le_congr (.eqRefl _) width read.andE₁) r

#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCharts
