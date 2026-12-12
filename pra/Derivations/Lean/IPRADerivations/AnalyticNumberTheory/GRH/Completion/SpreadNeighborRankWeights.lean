import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborWeightedAtlas

/-! Install the common denominator and the reciprocal automorphism
weights on all ranks. The predecessor of stage (i + 1, x) uses
exactly the same tables evaluated at (i, x), including the order
program which determines the list of chart orientations. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights

open_ipra
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborShellProgram (Parameters)
open SpreadNeighborAutomorphismList (order)
open SpreadNeighborFiniteGroup (metric subst_metric)
open SpreadNeighborIdentity (regular subst_regular)
open SpreadNeighborSource (Source)
open SpreadNeighborDenominator (denominator amount priced subst_priced denominator_at valid
  at_stage common_positive)
open SpreadNeighborWeightedAtlas (prices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Program where
  base : Tables
  params : Parameters
  height : PTm 1
  labels : PTm 1
  frameRows : PTm 1

namespace Program

def counts (A : Program) := A.base.atlas.rows
def orders (A : Program) := order A.params A.base.forms A.base.size
def den (A : Program) := denominator A.counts A.orders A.height
def weights (A : Program) := amount A.orders A.den
def previous : PTm 1 := pairT (pred (fstT (var 0))) (sndT (var 0))
def source (A : Program) : Source :=
  ⟨A.params,A.base.forms,A.base.size,A.weights,A.labels,previous⟩
def ambient (A : Program) : Tables :=
  {A.base with atlas := {A.base.atlas with ambient := A.weights, denominator := A.den}}

def checked (A : Program) (s y : PTm n) :=
  let M := inst1 A.params.forms y
  let N := inst1 A.base.size y
  lt zero M ⋏
    metric A.base.frames A.base.forms (inst1 A.frameRows y) N (inst1 A.params.limit y) s y ⋏
    regular A.base.forms M N (pairT s y)
def level (A : Program) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.counts (Syn.shift y)) ⟶ A.checked (var 0) (Syn.shift y))
def frames (A : Program) (x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.height (Syn.shift x)) ⟶ A.level (pairT (var 0) (Syn.shift x)))

ipra_subst checked [subst_inst1,subst_metric,subst_regular]
ipra_subst level [Syn.subst_shift,Syn.shift_subst,subst_inst1,subst_checked]
ipra_subst frames [Syn.subst_shift,Syn.shift_subst,subst_inst1,subst_level]

variable {A : Program} {x y i t : PTm n}

theorem previous_at (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 previous (pairT (succ i) x) ≐ pairT i x := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT (succ i) x] previous ≐ _
  simp only [previous,subst_pairT,PTm.subst_pred,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw* [fst_pair,snd_pair,pred_succ]

theorem positive (h : Γ ⊢[PRAAx] A.checked t y) :
    Γ ⊢[PRAAx] le one (inst2 A.orders t y) :=
  SpreadNeighborIdentity.positive (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _))) h.andE₁
    h.andE₂.andE₁ h.andE₂.andE₂

theorem valid_of_frames (h : Γ ⊢[PRAAx] A.frames x) :
    Γ ⊢[PRAAx] valid A.counts A.orders (inst1 A.height x) x := by
  ipra_enter [hi] using [SpreadNeighborDenominator.subst_positive,subst_inst1]
  have a := h.allOpen.wk.impE hi
  ipra_enter [ht] with [a] using [subst_level,subst_inst1]
  apply positive
  ipra_elim a at (var 0) with [ht] using [subst_checked]

theorem denominator_positive (i : PTm n) (h : Γ ⊢[PRAAx] A.frames x) :
    Γ ⊢[PRAAx] le one (inst1 A.den (pairT i x)) :=
  le_congr (.eqRefl _) (denominator_at _ _ _ _ _).eqSymm (common_positive (valid_of_frames h))

theorem paid (h : Γ ⊢[PRAAx] A.frames x) (hi : Γ ⊢[PRAAx] lt i (inst1 A.height x)) :
    Γ ⊢[PRAAx] priced A.orders A.weights (inst1 A.counts (pairT i x))
      (SpreadNeighborDenominator.common A.counts A.orders (inst1 A.height x) x) (pairT i x) :=
  at_stage (valid_of_frames h) hi (denominator_at _ _ _ _ _)

theorem adjacent (h : Γ ⊢[PRAAx] A.frames x) (hi : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x)) :
    Γ ⊢[PRAAx] prices A.ambient A.params A.source (inst1 A.counts (pairT i x)) (pairT (succ i) x) := by
  have e := denominator_at (Γ := Γ) A.counts A.orders A.height (succ i) x
  have u := paid h (le_trans (le_succ_self _) hi)
  have v := paid h hi
  ipra_rw [e.eqSymm] at u using [subst_priced]
  ipra_rw [e.eqSymm] at v using [subst_priced]
  refine .andI ?_ v
  change Γ ⊢[PRAAx] priced A.orders A.weights (inst1 A.counts (pairT i x))
    (inst1 A.den (pairT (succ i) x)) (inst1 previous (pairT (succ i) x))
  ipra_rw [previous_at] using [subst_priced]
  exact u

#print axioms valid_of_frames
#print axioms adjacent

end Program
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights
