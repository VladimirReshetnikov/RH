import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRelative

/-! Relative marked isometries give the full oriented mass
bound with both inverse searches carried out inside iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAtlasBound

open_ipra
open SpreadNeighborAtlas
open SpreadNeighborAnchor (anchor motion)
open SpreadNeighborRelative (coherent subst_coherent table own_at forward_at back_at at_anchor undo)
open SpreadNeighborCharts (orders assigned marks orientations ready)
open SpreadMassOrbit (mass marked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def good (A : Atlas) (d J x : PTm n) :=
  lt (label A d x) J ⋏ (width A d x ≐ inst2 A.source (label A d x) x) ⋏ coherent A d x

def geometry (A : Atlas) (J x : PTm n) :=
  Fm.all (live A (var 0) (Syn.shift x) ⟶ good A (var 0) (Syn.shift J) (Syn.shift x))

def positive (A : Atlas) (t x : PTm n) :=
  Fm.all (lt (var 0) (inst2 A.marks (Syn.shift t) (Syn.shift x)) ⟶
    le one (inst2 A.weight (var 0) (pairT (Syn.shift t) (Syn.shift x))))

def weights (A : Atlas) (J x : PTm n) :=
  orders (table A) J (common A x) x ⋏ Fm.all (lt (var 0) (count A (Syn.shift x)) ⟶
    (inst2 A.ambient (var 0) (Syn.shift x)*inst2 A.ambientOrder (var 0) (Syn.shift x) ≐
      common A (Syn.shift x)) ⋏ positive A (var 0) (Syn.shift x))

ipra_subst good [subst_label,subst_width,subst_coherent]
ipra_subst geometry [Syn.subst_shift,Syn.shift_subst,subst_live,subst_good]
ipra_subst positive [Syn.subst_shift,Syn.shift_subst]
ipra_subst weights [Syn.subst_shift,Syn.shift_subst,SpreadNeighborCharts.subst_orders,subst_count,
  subst_common,subst_positive]

theorem assign (A : Atlas) (t p r J x : PTm n) (h : Γ ⊢[PRAAx] geometry A J x)
    (a : Γ ⊢[PRAAx] live A (record t p r) x) :
    Γ ⊢[PRAAx] assigned (table A) A.weight p r t J x := by
  let d := record t p r
  have hd := fits A _ _ _ _ a
  have e : Γ ⊢[PRAAx] good A d J x := by
    ipra_elim h at d with [a] using [geometry,subst_live,subst_good]
  have localChart := at_anchor A d x a hd e.andE₂.andE₂
  have j := label_at (Γ := Γ) A t p r x
  have w := width_at (Γ := Γ) A t p r x
  have o := owner_at (Γ := Γ) t p r
  have ownerRead := localChart.andE₁.eqTrans o
  have g := localChart.andE₂.andE₁
  have inverse := undo A d x a hd e.andE₂.andE₂
  have b := inverse.eqTrans (congrPairT (mark_at t p r) (orientation_at t p r))
  let l := inst2 A.label r (pairT p (pairT t x))
  have f := forward_at (Γ := Γ) A r p l t x
  have owned := (congrInst2 (SpreadNeighborRelative.own A) j.eqSymm (.eqRefl x)).eqTrans
    ((own_at A (label A d x) x).eqTrans ownerRead)
  have rg := lt_congr f.eqSymm (congrInst2 A.ambientOrder o (.eqRefl _)) g
  have back := (congrInst2 (SpreadNeighborRelative.back A) f
    (congrPairT j.eqSymm (.eqRefl (pairT t x)))).eqTrans
      ((back_at A (motion A d x) (label A d x) t x).eqTrans b)
  have size := (w.eqSymm.eqTrans e.andE₂.andE₁).eqTrans (congrInst2 A.source j (.eqRefl x))
  exact .andI (lt_congr j (.eqRefl _) e.andE₁) (.andI size (.andI owned (.andI rg back)))

theorem at_mark (A : Atlas) (t p J x : PTm n) (h : Γ ⊢[PRAAx] geometry A J x)
    (ht : Γ ⊢[PRAAx] lt t (count A x)) (hp : Γ ⊢[PRAAx] lt p (inst2 A.marks t x))
    (hs : Γ ⊢[PRAAx] le one (inst2 A.weight p (pairT t x))) :
    Γ ⊢[PRAAx] orientations (table A) A.weight p t J (common A x) x := by
  refine .andI hs ?_
  ipra_enter [hr] with [h,ht,hp,hs] using [subst_count,subst_common,subst_geometry,
    SpreadNeighborCharts.subst_assigned]
  exact assign A _ _ _ _ _ h (live_at A _ _ _ _ ht hp hs hr)

theorem at_class (A : Atlas) (t J x : PTm n) (h : Γ ⊢[PRAAx] geometry A J x)
    (ht : Γ ⊢[PRAAx] lt t (count A x)) (s : Γ ⊢[PRAAx] positive A t x) :
    Γ ⊢[PRAAx] marks (table A) A.weight t J (common A x) x := by
  ipra_enter [hp] with [h,ht] using [subst_count,subst_common,subst_geometry,
    SpreadNeighborCharts.subst_orientations]
  exact at_mark A _ _ _ _ h ht hp (s.allOpen.wk.impE hp)

theorem certified (A : Atlas) (J x : PTm n)
    (ws : Γ ⊢[PRAAx] weights A J x) (h : Γ ⊢[PRAAx] geometry A J x) :
    Γ ⊢[PRAAx] ready (table A) A.weight (count A x) J (common A x) x := by
  refine .andI ws.andE₁ ?_
  ipra_enter [ht] with [h] using [subst_count,subst_common,subst_geometry,SpreadNeighborCharts.subst_marks]
  have a := ws.andE₂.allOpen.wk.impE ht
  exact .andI a.andE₁ (at_class A _ _ _ h ht a.andE₂)

theorem double_count (A : Atlas) (J x : PTm n)
    (hK : Γ ⊢[PRAAx] le one (common A x))
    (ws : Γ ⊢[PRAAx] weights A J x) (h : Γ ⊢[PRAAx] geometry A J x) :
    Γ ⊢[PRAAx] le (mass (marked (table A)) (count A x) x) (mass A.source J x) :=
  SpreadNeighborBound.double_count _ _ _ _ _ _ hK (certified A J x ws h)

#print axioms certified
#print axioms double_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAtlasBound
