import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborUniqueness

/-! The chart program needs only the two forward facts about
relative isometries. Representatives of isometric ambient lattices
coincide, and the finite ambient group contains the displayed
transition. Marked isometry cancellation then proves the inverse
condition needed by the orbit inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMatched

open_ipra
open SpreadNeighborAtlas
open SpreadNeighborRelative (relative subst_relative table sameMark subst_sameMark compares
  subst_compares coherent)
open SpreadNeighborCharts (orders subst_orders source)
open SpreadNeighborIsometries
open SpreadNeighborUniqueness (listed subst_listed orientation_lt)
open SpreadNeighborAtlasBound (geometry weights)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def link (U : Matrices) (A : Atlas) (N d e x : PTm n) :=
  (owner e ≐ owner d) ⋏ lt (relative A d e x) (inst2 A.ambientOrder (owner d) x) ⋏
  identified U A N d e x

def row (U : Matrices) (A : Atlas) (N J d x : PTm n) :=
  lt (label A d x) J ⋏ (width A d x ≐ inst2 A.source (label A d x) x) ⋏
  chart U A N d x ⋏ listed U A N d x ⋏
  Fm.all (live A (var 0) (Syn.shift x) ⟶
    (label A (var 0) (Syn.shift x) ≐ label A (Syn.shift d) (Syn.shift x)) ⟶
    link U A (Syn.shift N) (Syn.shift d) (var 0) (Syn.shift x))

def charts (U : Matrices) (A : Atlas) (N J x : PTm n) :=
  Fm.all (live A (var 0) (Syn.shift x) ⟶
    row U A (Syn.shift N) (Syn.shift J) (var 0) (Syn.shift x))

ipra_subst link [subst_owner,subst_relative,subst_identified]
ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_label,subst_width,subst_chart,subst_listed,
  subst_live,subst_link]
ipra_subst charts [Syn.subst_shift,Syn.shift_subst,subst_live,subst_row]

theorem at_row {U : Matrices} {A : Atlas} {N J x d : PTm n}
    (h : Γ ⊢[PRAAx] charts U A N J x) (hd : Γ ⊢[PRAAx] live A d x) :
    Γ ⊢[PRAAx] row U A N J d x := by
  ipra_elim h at d with [hd] using [charts,subst_live,subst_row]

theorem transition {U : Matrices} {A : Atlas} {N J d e x : PTm n}
    (h : Γ ⊢[PRAAx] row U A N J d x) (he : Γ ⊢[PRAAx] live A e x)
    (j : Γ ⊢[PRAAx] label A e x ≐ label A d x) :
    Γ ⊢[PRAAx] link U A N d e x := by
  have a := h.andE₂.andE₂.andE₂.andE₂
  ipra_elim a at e with [he,j] using [subst_live,subst_label,subst_link]

theorem cancel (U : Matrices) (A : Atlas) (N J d e c x : PTm n)
    (s : Γ ⊢[PRAAx] orders (table A) J (common A x) x)
    (h : Γ ⊢[PRAAx] charts U A N J x)
    (hd : Γ ⊢[PRAAx] live A d x) (he : Γ ⊢[PRAAx] live A e x) (hc : Γ ⊢[PRAAx] live A c x)
    (j : Γ ⊢[PRAAx] label A e x ≐ label A d x) (k : Γ ⊢[PRAAx] label A c x ≐ label A d x)
    (g : Γ ⊢[PRAAx] relative A c e x ≐ relative A d e x) :
    Γ ⊢[PRAAx] sameMark c d := by
  have a := at_row h hd
  have b := at_row h hc
  have v := transition a he j
  have w := transition b he (j.eqTrans k.eqSymm)
  have ord := (source _ _ _ _ _ s a.andE₁).andE₂
  have hr := orientation_lt A _ _ _ hc b.andE₂.andE₁ ord k
  exact SpreadNeighborUniqueness.unique U A N d e c x (at_row h he).andE₂.andE₂.andE₁
    a.andE₂.andE₂.andE₁ b.andE₂.andE₂.andE₁ a.andE₂.andE₂.andE₂.andE₁
    v.andE₂.andE₂ w.andE₂.andE₂ g k (w.andE₁.eqSymm.eqTrans v.andE₁) hc.andE₂.andE₁ hr

theorem paired (U : Matrices) (A : Atlas) (N J d e x : PTm n)
    (s : Γ ⊢[PRAAx] orders (table A) J (common A x) x)
    (h : Γ ⊢[PRAAx] charts U A N J x)
    (hd : Γ ⊢[PRAAx] live A d x) (he : Γ ⊢[PRAAx] live A e x)
    (j : Γ ⊢[PRAAx] label A e x ≐ label A d x) :
    Γ ⊢[PRAAx] compares A d e x := by
  have a := transition (at_row h hd) he j
  refine .andI a.andE₁ (.andI a.andE₂.andE₁ ?_)
  ipra_enter [hc,k,g] with [s,h,hd,he,j] using [subst_orders,subst_common,subst_charts,
    subst_live,subst_label,subst_relative,subst_sameMark]
  exact cancel U A _ _ _ _ _ _ s h hd he hc j k g

theorem consistent (U : Matrices) (A : Atlas) (N J d x : PTm n)
    (s : Γ ⊢[PRAAx] orders (table A) J (common A x) x)
    (h : Γ ⊢[PRAAx] charts U A N J x) (hd : Γ ⊢[PRAAx] live A d x) :
    Γ ⊢[PRAAx] coherent A d x := by
  ipra_enter [he,j] with [s,h,hd] using [subst_orders,subst_common,subst_charts,
    subst_live,subst_label,subst_compares]
  exact paired U A _ _ _ _ _ s h hd he j

theorem oriented (U : Matrices) (A : Atlas) (N J x : PTm n)
    (s : Γ ⊢[PRAAx] weights A J x) (h : Γ ⊢[PRAAx] charts U A N J x) :
    Γ ⊢[PRAAx] geometry A J x := by
  have a := s.andE₁
  ipra_enter [hd] with [a,h] using [subst_orders,subst_common,subst_charts,subst_live,
    SpreadNeighborAtlasBound.subst_good]
  have d := at_row h hd
  exact .andI d.andE₁ (.andI d.andE₂.andE₁ (consistent U A _ _ _ _ a h hd))

#print axioms oriented

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMatched
