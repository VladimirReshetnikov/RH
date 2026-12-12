import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPairedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryVertices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockNodesLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SubstPairLemmas

/-! Read the ordinary prime-window configuration at the packed cutoff
and recover the source and cofinality guards on the original datum. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open BlockNodesLift (source_at_packed)
open NearRowsBlockGrid (lift liftInputs cutoff_coordinate_at)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open SignedGammaWindowSelection.Grid (scalarAt)
open SubstPairLemmas (subst_pair_scale_floor)

def movingInputs (r : Request) := liftInputs r.queryPairedSource

def movingOrder (t : PTm 1) := lift (RHContourQuery.lift (two*t))

theorem movingOrder_eq (t : PTm 1) :
    movingOrder (succ t) = lift (two*succ (RHContourQuery.lift t)) := by
  unfold movingOrder RHContourQuery.lift scalarAt
  simp only [two,one,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

def cofinalGuard (r : Request) (t : PTm 1) : Fm PTm 1 :=
  source r.movingInputs.leftModulus r.movingInputs.twist ⋏
    le (cutoffWithPlaces r.movingInputs (movingOrder t)) cutoffCoordinate

theorem cofinal_source (r : Request) (t : PTm 1) :
    [r.cofinalGuard t] ⊢[PRAAx] source r.movingInputs.leftModulus r.movingInputs.twist ⋏
      source r.movingInputs.rightModulus r.movingInputs.twist := by
  have right : r.movingInputs.rightModulus = one := by
    simp only [movingInputs,liftInputs,queryPairedSource,lift,scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  rw [right]
  have h := (Prf.hyp0 : [r.cofinalGuard t] ⊢[PRAAx] r.cofinalGuard t).andE₁
  exact .andI h (.andI (le_refl one)
    (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁ (gcd_one_left _))))

theorem cofinal_large (r : Request) (t : PTm 1) :
    [r.cofinalGuard t] ⊢[PRAAx] le (cutoffWithPlaces r.movingInputs (movingOrder t)) cutoffCoordinate :=
  Prf.hyp0.andE₂

theorem query_floor_lift (r : Request) (t : PTm 1) :
    RHContourQuery.lift (r.cofinalFloor t) =
      cutoffWithPlaces r.queryPairedSource (RHContourQuery.lift (two*t)) := by
  unfold RHContourQuery.lift scalarAt cofinalFloor
  block_nodes_subst_unfold [subst_pair_scale_floor]
  all_goals
    simp only [pairedSource,queryPairedSource,RHContourQuery.lift,scalarAt,one,
      PTm.subst_succ,PTm.subst_zero]

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cofinal_guard_at (r : Request) (t : PTm 1) (k x : PTm n)
    (actual : Γ ⊢[PRAAx] source (scalarAt r.queryPairedSource.leftModulus x) (scalarAt r.queryPairedSource.twist x))
    (large : Γ ⊢[PRAAx] le (scalarAt (cutoffWithPlaces r.queryPairedSource (RHContourQuery.lift (two*t))) x) k) :
    Γ ⊢[PRAAx] (r.cofinalGuard t).subst (fun _ => pairT k x) := by
  unfold cofinalGuard
  refine .andI (source_at_packed r.queryPairedSource.leftModulus r.queryPairedSource.twist k x actual) ?_
  simpa only [movingInputs,movingOrder,subst_le,scalarAt] using
    le_congr (BlockNodesLift.floor_at_packed subst_pair_scale_floor r.queryPairedSource (RHContourQuery.lift (two*t)) k x).eqSymm
      (cutoff_coordinate_at k x).eqSymm large

theorem query_source (r : Request) (x i j : PTm n)
    (actual : Γ ⊢[PRAAx] source (scalarAt modulus x) (scalarAt r.d x)) :
    Γ ⊢[PRAAx] source (scalarAt r.queryPairedSource.leftModulus (RHContourQuery.atPoint x i j))
      (scalarAt r.queryPairedSource.twist (RHContourQuery.atPoint x i j)) := by
  have lifted := Prf.eqSubst (source modulus r.d) (fun _ => x)
    (fun _ => fstT (RHContourQuery.atPoint x i j))
    (fun _ => (fst_pair x (pairT i j)).eqSymm)
    (by simpa only [BlockNodesLift.subst_source,scalarAt] using actual)
  simpa only [BlockNodesLift.subst_source,queryPairedSource,RHContourQuery.lift,scalarAt,
    Syn.subst_subst,subst_fstT,Syn.subst_var] using lifted

theorem cofinal_guard_query (r : Request) (t : PTm 1) (k x i j : PTm n)
    (actual : Γ ⊢[PRAAx] source (scalarAt modulus x) (scalarAt r.d x))
    (large : Γ ⊢[PRAAx] le (scalarAt (r.cofinalFloor t) x) k) :
    Γ ⊢[PRAAx] (r.cofinalGuard t).subst (fun _ => pairT k (RHContourQuery.atPoint x i j)) := by
  apply r.cofinal_guard_at t k _ (r.query_source x i j actual)
  rw [← r.query_floor_lift t]
  exact le_congr (RHContourQuery.lifted (r.cofinalFloor t) x i j).eqSymm (.eqRefl _) large

theorem cofinal_guard_base {Δ : List (Fm PTm 1)} (r : Request) (t k : PTm 1)
    (hN : Δ ⊢[PRAAx] le (num 100) r.N)
    (large : Δ ⊢[PRAAx] le (r.cofinalFloor t) k) :
    Δ ⊢[PRAAx] (r.cofinalGuard t).subst (fun _ => pairT k (RHContourQuery.base (var 0))) := by
  exact r.cofinal_guard_query t k (var 0) zero zero
    (by simpa only [DecayGridConcrete.scalarAt_var] using r.selected hN)
    (by simpa only [DecayGridConcrete.scalarAt_var] using large)

#print axioms cofinal_guard_at
#print axioms cofinal_guard_base

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
