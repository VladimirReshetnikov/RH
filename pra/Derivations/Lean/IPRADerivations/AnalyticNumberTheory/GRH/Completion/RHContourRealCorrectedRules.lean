import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionPath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealJointStep

/-! The corrected Mellin germ can advance as soon as the next
determinant margin has been established from the current observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCorrectedRules

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleClock (degreeProgram)
open FinitePolePilotIteration (stageObservation)
open GaussianRationalHorner (qadd qmul)
open MarginStepInduction (allBelow all_below_at marginAt subst_allBelow subst_marginAt)
open OneBlockNodesStage (stageDemand stageK)
open PoleSumChart (polarApart)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourCorrectionPath (guards program subst_guards)
open RHContourRealJointStep (argument rules weight windows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem extend (f a b : PTm 2) (i x : PTm n)
    (past : Γ ⊢[PRAAx] allBelow f a b i x)
    (next : Γ ⊢[PRAAx] marginAt f a b (succ i) x) :
    Γ ⊢[PRAAx] allBelow f a b (succ i) x := by
  unfold allBelow
  ipra_enter [hj] with [past,next] using [subst_allBelow,subst_marginAt]
  ipra_scope j sh Δ shifting [i,x]
  refine .orE (lt_or_le i' j) ?_ ?_
  · ipra_branch late with [hj,next]
    have same := le_antisymm hj late
    ipra_transport next using [same]
    exact same.eqSymm
  · ipra_branch early with [past]
    exact all_below_at f a b i' x' j past early

variable (g : Grid) (c : PTm 1) (amplitude : PTm 2)

def nextMargin (G : PTm 3) (f a b : PTm 2) (T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    stageObservation (weight g amplitude) (argument g) (windows g c) degreeProgram G (var 0)
      (ap3 (stageDemand g c) (var 0) (stageK g c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x))
        (Syn.shift x)) (Syn.shift x) ⟶
    allBelow f a b (var 0) (Syn.shift x) ⟶ marginAt f a b (succ (var 0)) (Syn.shift x))

def clearance (rb r R S : PTm 1) (ctr f a b : PTm 2) (T x F : PTm n) : Fm PTm n :=
  .all (le (var 0) (Syn.shift T) ⟶ allBelow f a b (var 0) (Syn.shift x) ⟶
    polarApart (inst1 rb (Syn.shift x)) (inst1 r (Syn.shift x)) (inst1 R (Syn.shift x))
      (inst1 S (Syn.shift x)) (inst2 ctr (var 0) (Syn.shift x)) one (Syn.shift F))

ipra_subst clearance [subst_allBelow,PoleSumChart.subst_polarApart,Syn.shift_subst,Syn.subst_shift]

theorem clearance_at (rb r R S : PTm 1) (ctr f a b : PTm 2) (T x F i : PTm n)
    (far : Γ ⊢[PRAAx] clearance rb r R S ctr f a b T x F)
    (hi : Γ ⊢[PRAAx] le i T) (prior : Γ ⊢[PRAAx] allBelow f a b i x) :
    Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r x) (inst1 R x) (inst1 S x) (inst2 ctr i x) one F := by
  ipra_elim far at i with [hi,prior] using [clearance,PoleSumChart.subst_polarApart]

def shifts (μ : PTm 1) (ctr : PTm 2) (T x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    qadd (inst2 ctr (var 0) (Syn.shift x)) (qmul (inst1 μ (Syn.shift x)) LogDerivGermOverlap.half) ≐
      inst2 ctr (succ (var 0)) (Syn.shift x))

theorem assemble (K rb f r R S μ Q d : PTm 1) (ctr det a b : PTm 2)
    (T P x A B F M V A0 AR : PTm n)
    (fixed : Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR)
    (advance : Γ ⊢[PRAAx] nextMargin g c amplitude (program K rb f r R S μ Q d ctr) det a b T P x)
    (apart : Γ ⊢[PRAAx] clearance rb r R S ctr det a b T x F)
    (move : Γ ⊢[PRAAx] shifts μ ctr T x) :
    Γ ⊢[PRAAx] rules g amplitude c (program K rb f r R S μ Q d ctr) det a b T P x := by
  unfold rules
  ipra_enter [ht,seen,prior] with [fixed,apart] using [subst_guards,subst_clearance]
  ipra_scope t sh Δ shifting [T,P,x,A,B,F,M,V,A0,AR]
  have margin := ((advance.allOpen.wk.wk.wk.impE ht).impE seen).impE prior
  have later := extend det a b t x' prior margin
  have here := clearance_at rb r R S ctr det a b T' x' F' t apart (le_of_lt ht) prior
  have there := clearance_at rb r R S ctr det a b T' x' F' (succ t) apart ht later
  exact .andI margin (RHContourCorrectionPath.step K rb f r R S μ Q d ctr g c
    T' P' x' A' B' F' M' V' A0' AR' t fixed ht here there (move.allOpen.wk.wk.wk.impE ht))

#print axioms assemble

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCorrectedRules
