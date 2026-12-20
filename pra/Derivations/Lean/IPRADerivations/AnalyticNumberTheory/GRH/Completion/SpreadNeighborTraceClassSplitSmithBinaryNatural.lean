import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianProductCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinarySquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryComplete

/-! The nonzero conic point yields a positive solution of a natural-number equation. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCell (isIntCell isIntCell_qadd)
open GaussianRationalHorner (qmul qadd qzero canonical subst_qmul subst_qadd subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open Slim (size size_nil)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D X Y U a b d : PTm n}

def normEq (d x y : PTm n) :=
  x*x + num 9239*(y*y) ≐ num 4*d*y

ipra_subst normEq

private theorem collapse (h : Γ ⊢[PRAAx] qadd (qadd (qadd (qmul X X) (qmul Y X))
    (qmul D (qmul Y Y))) (qmul U Y) ≐ qzero) (f : Γ ⊢[PRAAx] Y ≐ qzero) :
    Γ ⊢[PRAAx] qmul X X ≐ qzero := by
  ipra_rw [f] at h using [subst_qmul,subst_qadd,subst_qzero]
  exact Prf.eqTrans (by ipra_gauss_eq) h

export GaussianProductCancellation (cancel_natural)

theorem positive_y (hd : Γ ⊢[PRAAx] le one d) (c : Γ ⊢[PRAAx] canonical a)
    (f : Γ ⊢[PRAAx] canonical b) (h : Γ ⊢[PRAAx] conic a b)
    (g : Γ ⊢[PRAAx] neg ((a ≐ qzero) ⋏ (b ≐ qzero)))
    (x : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint d) a))
    (y : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint d) b)) :
    Γ ⊢[PRAAx] lt zero (size (qmul (naturalPoint d) b)) := by
  have e := clear_eq (naturalPoint d) h
  ipra_cases (lt_or_le zero (size (qmul (naturalPoint d) b))) as [p,r] with [hd,c,f,g,x,y,e]
  · exact p
  · have z := size_nil y r
    have u := square_zero x (collapse e z)
    exact .botE _ (g.impE (.andI (cancel_natural hd c u) (cancel_natural hd f z)))

theorem equation (h : Γ ⊢[PRAAx] conic a b)
    (x : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint d) a))
    (y : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint d) b)) :
    let X := qmul (naturalPoint d) a
    let Y := qmul (naturalPoint d) b
    Γ ⊢[PRAAx] normEq d (size (trace X Y)) (size Y) :=
  norm_read (isIntCell_qadd (isIntCell_qadd x x) y) y
    ((complete (clear_eq (naturalPoint d) h)).eqTrans (qmul_congr (natural_point_mul _ _) (.eqRefl _)))

#print axioms cancel_natural
#print axioms positive_y
#print axioms equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
