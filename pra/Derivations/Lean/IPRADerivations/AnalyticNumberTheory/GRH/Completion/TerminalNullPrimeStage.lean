import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveBranch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeSelectorCases

/-! # The prime calculation for a prescribed lift

The same branch fixes the curve gaps, the exponential scale,
the cleared power and the exceptional charge. The depth parameter
t counts positive columns after the first. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gaps_bounded full_gap_at subst_fullGaps)
open LeanProofs.IPRA.Analysis.GradedExponential (selectorCeiling)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SignedFloor (zceil)
open Primes (prime)
open Totient (phi)
open PrimeRemainderPlaceWeights (zeroAllowance)
open ExponentialScales (inertDegree ramifiedDegree scales)
open TerminalNullChoice.Stage (level baseShift columnOffset boxOffset)
open TerminalGainSelectedCount (members)
open LiftSubst.Theta (CurveBranch)

variable {k : ℕ} {Γ : List (Fm PTm k)}

namespace LiftSubst.Theta.CurveBranch

def depth (s : CurveBranch) (t : PTm k) := match s with
  | .inert => two*succ t
  | .ramified => succ t

def denominator (s : CurveBranch) (p : PTm k) := match s with
  | .inert => inertDegree p
  | .ramified => ramifiedDegree p

def rate (s : CurveBranch) (p : PTm k) := match s with
  | .inert => inertDegree p
  | .ramified => monus p one

def scale (s : CurveBranch) (p : PTm k) := match s with
  | .inert => p+one
  | .ramified => two

theorem scale_laws (s : CurveBranch) (p : PTm k) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (s.rate p) (s.denominator p) ⋏ scales p (s.denominator p) (s.rate p) (s.scale p) := by
  cases s with
  | inert => exact .andI (le_refl _) (ExponentialScales.inert p hp)
  | ramified =>
    exact .andI (le_congr (Common.mul_one_right (monus p one)) (.eqRefl _)
      (mul_le_mul_left _ Common.one_le_two)) (ExponentialScales.ramified p hp)

theorem limited (s : CurveBranch) (t : PTm k) :
    Γ ⊢[PRAAx] boundedEdges (s.gaps t) (s.depth t) (s.count t) := by
  cases s with
  | inert => exact positive_gaps_bounded one (succ t) (two*succ t) (le_add_right _ _)
  | ramified =>
    dsimp only [gaps,depth,count,boundedEdges]
    ipra_enter [hi] using [subst_fullGaps]
    exact le_congr (full_gap_at _ _ hi).eqSymm (.eqRefl _) (Common.le_of_lt_succ hi)

end LiftSubst.Theta.CurveBranch

/-- A stage is specified directly by its arithmetic parameters.
The arrays of weights, orders, routes and multiplicities are computed. -/
structure PrimeStage (k : ℕ) where
  branch : CurveBranch
  d : PTm k
  p : PTm k
  q : PTm k
  D : PTm k
  places : PTm k
  x : PTm k
  N : PTm k
  b : PTm k
  m : PTm k
  h : PTm k
  j : PTm k
  g : PTm k
  marks : PTm k
  t : PTm k

namespace PrimeStage

variable (a : PrimeStage k)

def degree := stageDegree a.D a.q a.places a.x a.N a.b a.m a.h a.j a.g
def counts := stageCounts a.D a.q a.places a.x a.N a.b a.m a.h a.j a.g
def rank := level a.m a.h a.j
def fees := stageFees a.p (a.branch.depth a.t) a.marks a.counts a.D a.rank
  (a.branch.gaps a.t) (a.branch.count a.t)

def exceptional := match a.branch with
  | .inert => (zero : PTm k)
  | .ramified => phi a.D*zeroAllowance a.x a.N a.b a.m
      (columnOffset a.m a.h a.j a.g) (boxOffset a.m a.h a.j a.g)

def allowance := stageAllowance a.d a.p a.q a.D a.places a.x a.N a.b a.m a.h a.j a.g a.marks
  (positiveGaps a.branch.step (succ a.t)) (succ a.t) (a.branch.denominator a.p)
  (a.branch.rate a.p) (a.branch.scale a.p) a.exceptional

def lower (cost w : PTm k) :=
  zceil a.allowance (two*fact a.N*a.branch.denominator a.p) - ZT.ofNat (w+cost)

def branchCondition : Fm PTm k := match a.branch with
  | .inert => neg (a.p ≐ a.d) ⋏ inst2 quadM a.p a.d ≐ one
  | .ramified => a.p ≐ a.d ⋏ le (num 3) a.q ⋏ dvd a.q a.D ⋏ members a.q a.D a.places

def valid :=
  prime a.p ⋏ neg (dvd a.p a.D) ⋏ le one a.D ⋏ le one a.x ⋏ le a.x a.N ⋏ le one a.b ⋏
  dvd (a.D*a.N) a.b ⋏ lt one a.m ⋏ le one a.h ⋏ le (baseShift a.m a.h) (succ two*a.g) ⋏
  le a.N (pw a.p (succ a.t)) ⋏ a.branchCondition

theorem selector (degree cost w : PTm k) (ok : Γ ⊢[PRAAx] a.valid)
    (mass : Γ ⊢[PRAAx] le a.degree degree) :
    Γ ⊢[PRAAx] zle (a.lower cost w)
      (selectorCeiling a.p (a.branch.depth a.t) (a.branch.denominator a.p) (a.branch.rate a.p)
        (a.branch.scale a.p) degree cost w a.fees) := by
  obtain ⟨s,d,p,q,D,places,x,N,b,m,h,j,g,M,t⟩ := a
  unfold valid at ok
  ipra_rcases ok as ⟨hp,nd,hD,hx,hN,hb,div,hm,hh,room,far,branch⟩
  cases s with
  | inert =>
    exact inert_stage_selector d p q D places x N b m h j g M (succ t) degree cost w
      hp nd branch.andE₁ branch.andE₂ hD hx hN hb div hm hh room far mass
  | ramified =>
    exact ramified_stage_selector d p q D places x N b m h j g M (succ t) degree cost w
      hp nd branch.andE₁ branch.andE₂.andE₁ branch.andE₂.andE₂.andE₁ branch.andE₂.andE₂.andE₂
      hD hx hN hb div hm hh room far mass

#print axioms CurveBranch.scale_laws
#print axioms CurveBranch.limited
#print axioms selector

end PrimeStage
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
