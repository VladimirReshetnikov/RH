import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSignedHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalAmountReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyScalar

/-! Scalar reduction with one greedy trajectory, one cleared charge and one
rational height query. The selected rank, translate count, level, rounding
allowances, prime support and logarithm clock are computed. The spread data,
a nonzero rational with valuation and absolute-value bounds, and a reading
at this same charge and these same volume halves remain to be supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedProducer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalPrimeValuation (nonzero)
open ScalarElevenCofinal (scalarAtCutoff11)
open SpreadGreedyScalar (rank translates data selection)
open TerminalAmountReserve (allowances error level)
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalJoinNearBound (farCutoff base loss charge shortPosHalf shortNegHalf
  shortVolumeRow longHeightBudget near_scalar_of_height_budget)
open TerminalSignedHeight (support archimedean reading)

variable {Γ : List (Fm PTm 1)}

def difference (S : Inputs) (n t M r v H vp vm gp gm τ s : PTm 1) :=
  completionHeightDifference (farCutoff S n t) (base S n t) (level S n t M)
    r v H (loss S n t M) vp vm gp gm (charge S n t M τ s)

theorem long_budget (S : Inputs) (n t M r v H vp vm gp gm τ s : PTm 1)
    (x T C k m U V D p : PTm 1)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
    (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] le two (error S n t M r))
    (hx : Γ ⊢[PRAAx] nonzero x)
    (places : Γ ⊢[PRAAx] signedBounds T (support x k C) x k m)
    (cap : Γ ⊢[PRAAx] archimedean x k U V)
    (read : Γ ⊢[PRAAx] reading T (support x k C) k m U V D p
      (difference S n t M r v H vp vm gp gm τ s)) :
    Γ ⊢[PRAAx] longHeightBudget S n t M (level S n t M) r v H vp vm gp gm τ s
      (error S n t M r) :=
  TerminalSignedHeight.height x T C k m U V D p _ _ _ r v H _ vp vm gp gm _ _
    hm hk hv hD he hx places cap read

variable (S : Inputs) (t M : PTm 1) (q R P : PTm 2) (v d s f Z A B y : PTm 1)
  (H gp gm x T C k m U V D p : PTm 1)
  (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
  (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
  (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
  (hM : Γ ⊢[PRAAx] le one M)
  (obs : Γ ⊢[PRAAx] data S cutoffCoordinate t M q R P v d s f Z A B y)
  (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
  (hv : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
  (hx : Γ ⊢[PRAAx] nonzero x)
  (places : Γ ⊢[PRAAx] signedBounds T (support x k C) x k m)
  (cap : Γ ⊢[PRAAx] archimedean x k U V)
include srcF srcG large hM obs hm hk hv hD hx places cap

theorem scalar (vp vm : PTm 1) :
    let n := cutoffCoordinate
    let r := rank S n t M q R v s y
    (Γ ⊢[PRAAx] shortVolumeRow S n t M r H vp vm gp gm (error S n t M r)) →
    (Γ ⊢[PRAAx] reading T (support x k C) k m U V D p
      (difference S n t M r v H vp vm gp gm (translates S n t M v s) s)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro n r upper read
  ipra_rcases selection S n t M q R P v d s f Z A B y srcF srcG large hM obs as
    ⟨frac,hr,fit,count⟩
  ipra_rcases allowances S n t M r srcF srcG large hM hr as ⟨he,reserve,lev⟩
  exact near_scalar_of_height_budget S n t M r v H vp vm gp gm _ _ _ _ s
    srcF srcG large hM hr fit frac count reserve lev upper
    (long_budget S n t M r v H vp vm gp gm _ s x T C k m U V D p hm hk hv hD he hx places cap read)

theorem scalar_short :
    let n := cutoffCoordinate
    let r := rank S n t M q R v s y
    let vp := shortPosHalf S n t M r H gp (error S n t M r)
    let vm := shortNegHalf S n t M r gm
    (Γ ⊢[PRAAx] reading T (support x k C) k m U V D p
      (difference S n t M r v H vp vm gp gm (translates S n t M v s) s)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 S t M) := by
  intro n r vp vm read
  have hr := (selection S n t M q R P v d s f Z A B y srcF srcG large hM obs).andE₂.andE₁
  ipra_rcases allowances S n t M r srcF srcG large hM hr as ⟨he,reserve,lev⟩
  exact SpreadGreedyScalar.scalar_short S t M q R P v d s f Z A B y H gp gm _ _ _
    srcF srcG large hM obs reserve lev
    (long_budget S n t M r v H vp vm gp gm _ s x T C k m U V D p hm hk hv hD he hx places cap read)

#print axioms scalar
#print axioms scalar_short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedProducer
