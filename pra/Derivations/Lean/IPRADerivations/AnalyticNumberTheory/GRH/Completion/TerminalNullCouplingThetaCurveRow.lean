import IPRADerivations.Algebra.FiniteSeries.QuadraticFrobeniusForms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedForm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShrinkForms

/-! One reduced curve equation suffices at each weighted form.

The branch determines the gap list, number of rows and a single
coefficient table. Only the parameter Y and its exponent E vary with
the row of the matrix. The agreement with the high-precision source
is tested after retaining the specified parameter coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

inductive CurveBranch
  | inert
  | ramified

def CurveBranch.guard (s : CurveBranch) (p : PTm n) :=
  match s with
  | .inert => le two p
  | .ramified => rem p two ≐ one

def CurveBranch.gaps (s : CurveBranch) (t : PTm n) :=
  match s with
  | .inert => positiveGaps two (succ t)
  | .ramified => fullGaps (succ t)

def CurveBranch.count (s : CurveBranch) (t : PTm n) :=
  match s with
  | .inert => succ t
  | .ramified => succ (succ t)

def CurveBranch.table (s : CurveBranch) (p F R S t C X : PTm n) :=
  match s with
  | .inert => inertTable p F R S (succ t) C X
  | .ramified => ramifiedTable p F R S t C X

def CurveBranch.equations (s : CurveBranch) (p F R S d L M h C X Y E : PTm n) :=
  match s with
  | .inert => inertForm p F R S d L M h C X Y E
  | .ramified => ramifiedForm p F R S d L M h C X Y E

def curveRow (s : CurveBranch) (q D p I F R S d L M h C X Y E A : PTm n) :=
  let N := wordLength d L
  jetSupport wordMask (pairT d L) q D N A ⋏
    jetVanish q D N A (FiniteSeries.wordBlock d L * two) ⋏
    s.equations p F R S d L M h C X Y E ⋏
    (projectJet p I N A ≐ projectJet p I N E)

theorem shrink_of_curve_row (s : CurveBranch) (q D p I F R S d L M h C X Y E A t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hT : Γ ⊢[PRAAx] le (succ t) d) (cut : Γ ⊢[PRAAx] lt d (pw p (succ t)))
    (valid : Γ ⊢[PRAAx] s.guard p)
    (data : Γ ⊢[PRAAx] curveRow s q D p I F R S d L M h C X Y E A) :
    Γ ⊢[PRAAx] shrinkInput q D p I F R S d L (s.gaps t) (s.table p F R S t C X) (s.count t) M h A := by
  unfold curveRow at data
  dsimp only at data
  ipra_rcases data as ⟨supp,low,eqn,read⟩
  refine .andI supp (.andI low (read.eqTrans (jet_map_congr _ _ _ ?_)))
  cases s with
  | inert => exact inert_form_gaps _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR cut eqn
  | ramified => exact ramified_form_gaps _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR hT cut valid eqn

#print axioms shrink_of_curve_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
