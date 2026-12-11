import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSingleCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightLists

/-! The cover for the ordinary determinant is a program of the actual
untwisted list. Only the number of occurrences in a fixed enlarged
box requires a bound to choose a stage-independent spacing. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionCompactEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ContourJoinTwoLists (refinement_ge)
open OrdinaryInvolutionContourEndpoint (lengthFloor)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionSingleCover (budget rh_of_selected_and_single_cover)
open OrdinaryInvolutionTowerContour (Chart chart chart_length)
open OrdinaryInvolutionTubeEndpoint (model)
open RHContourCompact (compact size length_eq covers)
open RHContourRightLists (all_roots)
open RHContourRightMargin (scale)
open RHContourTowerContext (context)
open RHContourTubeContinuation (degree estimates)
open RHContourTubeMarks (S paid)
open RHContourTubeZone (cover)
open RHEndpointUnit (cutoff unitContext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def list (c : Chart n) := compact c.J c.Ru
def reserve (c : Chart n) (m : PTm n) := m+scale modulus c.J
def total (c : Chart n) (m : PTm n) := budget c (reserve c m)
def window (c : Chart n) (m K κ Pw : PTm n) := model c (total c m) (list c) K κ Pw

theorem short (c : Chart n) (m : PTm n)
    (h : Γ ⊢[PRAAx] le (size c.J c.Ru) m) :
    Γ ⊢[PRAAx] le (length (list c)) (reserve c m) :=
  le_congr (length_eq _ _).eqSymm (.eqRefl _) (le_trans h (le_add_right _ _))

theorem covered (c : Chart n) (m : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hL : Γ ⊢[PRAAx] le (num 8) c.L)
    (late : Γ ⊢[PRAAx] le c.r.split c.k) :
    Γ ⊢[PRAAx] cover c.J (S c.T (total c m)) (list c) c.Ru := by
  let M := total c m
  have hE := (paid c.J c.T M (list c) hT).andE₁
  have fits : Γ ⊢[PRAAx] le (succ M) (S c.T M) :=
    le_congr (.eqRefl _) (mul_comm _ _) (refinement_ge _ _ hE)
  have hM : Γ ⊢[PRAAx] le (scale modulus c.J) M := le_trans (le_add_left _ _) (le_add_right _ _)
  have cost := le_trans (Common.succ_le_succ hM) fits
  have hk : Γ ⊢[PRAAx] le (num 550) c.k :=
    le_trans (le_trans (le_add_left _ c.r.ks) (le_add_right _ _)) late
  have hq : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  exact covers _ _ _ (all_roots modulus c.J c.k c.L _ hq hk hL cost)

structure Inputs (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  m : PTm 2
  K : PTm 2
  κ : PTm 2
  B : PTm 2
  Pw : PTm 2
  lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  selected : context unitContext cutoff y L ⊢[PRAAx] (chart cutoff y L k).r.selected
  count : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] le (size c.J c.Ru) m
  table : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] length Pw ≐ succ (degree (window c m K κ Pw) B)
  analytic : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] estimates (window c m K κ Pw) B

def Inputs.toSingleCover {y : PTm 1} (a : Inputs y) : OrdinaryInvolutionSingleCover.Inputs y := by
  let c := chart cutoff y a.L a.k
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  have hT := chart_length cutoff y a.L a.k hn
  have h8 : unitContext ⊢[PRAAx] le (num 8) a.L :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) a.lengthPaid
  have hL : context unitContext cutoff y a.L ⊢[PRAAx] le (num 8) c.L :=
    (HighStageRootsCut.shifted_length a.L h8).wk.wk.wk.wk.wk.wk.wk
  exact ⟨a.L,a.k,reserve c a.m,list c,a.K,a.κ,a.B,a.Pw,a.lengthPaid,a.late,a.selected,
    short c a.m a.count,covered c a.m hT hL a.late,a.table,a.analytic⟩

theorem rh_of_selected_and_compact_count (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_selected_and_single_cover a.toSingleCover b.toSingleCover

#print axioms short
#print axioms covered
#print axioms rh_of_selected_and_compact_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionCompactEndpoint
