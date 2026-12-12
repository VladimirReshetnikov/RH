import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionBaseClear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftContinuation

/-! For the selected prime, the enlarged root count and all
clearances are already proved. It suffices to give the polynomial
table with its local bounds and a single seed on the open right
strip. Neither the prime nor a clearance is an input. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionShiftEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ChartDictionaryAffine (centreCap)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CutTransferCloseEndpoint (gapDenominator gap_denominator_positive)
open CutTransferCloseSize (gap_small)
open CutTransferCut (HighStageCut)
open CutTransferFinal (rh_of_high_stage_cut)
open FarRightLinks (natural_inverse natural_lower)
open FarRightSums (untwistedRoots)
open GeneratedExponentTables (count)
open HighStageRootsCut (high_stage_cut_of_left)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionBaseClear (clear)
open OrdinaryInvolutionClassContour (selected_empty)
open OrdinaryInvolutionCompactEndpoint (list reserve total short covered)
open OrdinaryInvolutionContourEndpoint (lengthFloor length_paid)
open OrdinaryInvolutionFixedScale (window compact_count)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionSelection (select)
open OrdinaryInvolutionSingleCover (selected_separation)
open OrdinaryInvolutionTowerContour (Chart chart chart_length)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedRectangleRootSelection (crossingCount)
open RHContourAppend (count_le_append_right)
open RHContourCompactCount (bound)
open RHContourContinuation (P)
open RHContourControl (caps)
open RHContourPrincipalCut (subst_crossingCount)
open RHContourSeed (seed)
open RHContourShiftContinuation (degree sized seedPrecision regular estimates nodes_of_separated)
open RHContourShiftedSeed (rightCentre)
open RHContourTowerContext (context count_in_context)
open RHContourTubeContradiction (of_continuation)
open RHContourTubeMarks (S U scale horizontal vertical)
open RHContourWindow (Window)
open RHEndpointUnit (cutoff unitContext)
open RHLevelTowerChain (towerLevel tower_level_eq)
open RHRootGuardEndpoint (cutoff_le_double)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def analytic (w : Window n) (B : PTm n) :=
  let table := P (sized w B)
  let right := rightCentre w.J w.S
  regular w B ⋏ caps w.J w.S w.X w.U table w.S B ⋏
    centreCap table right one (two*w.S) B one ⋏
    seed table w.K w.rb w.κ w.f w.r0 w.Ru w.Rt right w.S (seedPrecision w B)

theorem contradiction (c : Chart n) (K κ Pw B : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hL : Γ ⊢[PRAAx] le (num 8) c.L)
    (late : Γ ⊢[PRAAx] le c.r.split c.k)
    (table : Γ ⊢[PRAAx] length Pw ≐ succ (degree (window c K κ Pw) B))
    (given : Γ ⊢[PRAAx] analytic (window c K κ Pw) B) :
    let w := window c K κ Pw
    (Γ ⊢[PRAAx] le one (crossingCount c.J w.S w.X w.U (principalRoots towerLevel c.J c.L))) →
    (Γ ⊢[PRAAx] Fm.bot) := by
  intro w pos
  let m := bound modulus c.J
  let M := total c m
  let W := list c
  have ok := select c hT
  have len : Γ ⊢[PRAAx] le one c.r.L :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hT)
  have short' := short c m (compact_count c hL late)
  have hW : Γ ⊢[PRAAx] le (length W) M := le_trans short' (le_add_right _ _)
  have hS : Γ ⊢[PRAAx] le one w.S := le_trans (by ipra_pos) (scale c.T M hT)
  have wide : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 12) := by ipra_le!
  ipra_rcases horizontal c.J c.T M W hT hW as ⟨_,_,_,_,inside⟩
  have high := (vertical c.J c.T M W hT hW).andE₂
  have none := selected_empty c.r c.k w.S w.X w.U (le_add_left _ _) len wide ok late hS inside high
  have eq : Γ ⊢[PRAAx] (towerLevel : PTm n) ≐ modulus := tower_level_eq
  have p : Γ ⊢[PRAAx] le one (crossingCount c.J w.S w.X w.U (principalRoots modulus c.J c.L)) := by
    ipra_transport pos with [eq] using [subst_crossingCount,subst_principalRoots]
  have countU := le_trans p (count_le_append_right c.J w.S w.X w.U (untwistedRoots modulus c.J c.k) _)
  have gu := covered c m hT hL late
  have gt := selected_separation c (reserve c m) W hT short' late ok
  unfold analytic at given
  ipra_rcases given as ⟨poly,upper,right⟩
  have ready : Γ ⊢[PRAAx] estimates w B :=
    .andI upper (.andI (clear c K κ Pw hT hL late) right)
  exact of_continuation c.J c.T M W c.Ru c.Rt K κ (naturalPoint (succ (count modulus))) Pw
    (degree w B) hT hW gu none.andE₂ gt (natural_inverse _) (natural_lower _) table
    (fun hs hx hu hh iu it gap => nodes_of_separated w B hs hx hu hh iu it gap poly ready)
    countU none.andE₁

structure Inputs (y : PTm 1) where
  L : PTm 1
  k : PTm 2
  K : PTm 2
  κ : PTm 2
  B : PTm 2
  Pw : PTm 2
  lengthPaid : unitContext ⊢[PRAAx] le (lengthFloor cutoff y) L
  late : context unitContext cutoff y L ⊢[PRAAx] le (chart cutoff y L k).r.split k
  table : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] length Pw ≐ succ (degree (window c K κ Pw) B)
  upper : let c := chart cutoff y L k
    context unitContext cutoff y L ⊢[PRAAx] analytic (window c K κ Pw) B

theorem high_cut (y : PTm 1) (a : Inputs y) (hy : unitContext ⊢[PRAAx] le (num 100) y) :
    HighStageCut unitContext cutoff y one (reportSplitStage one (reportJT one y) a.L) (num 15)
      (gapDenominator (reportLT cutoff)) := by
  let c := chart cutoff y a.L a.k
  let M := total c (bound modulus c.J)
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  have ht := report_length_paid cutoff hn
  have hL := le_trans ht (length_paid cutoff y a.L a.lengthPaid)
  have gap : unitContext ⊢[PRAAx] le ((num 16*reportLT cutoff)*num 15) (gapDenominator (reportLT cutoff)) := by
    ipra_le! with [gap_small _ ht,ht] using [gapDenominator]
  refine high_stage_cut_of_left cutoff y one a.L _ _ hn (le_refl _) hL (gap_denominator_positive _) gap ?_
  have hT := chart_length cutoff y a.L a.k hn
  have h8 : unitContext ⊢[PRAAx] le (num 8) a.L :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) a.lengthPaid
  have lift : context unitContext cutoff y a.L ⊢[PRAAx] le (num 8) c.L :=
    (HighStageRootsCut.shifted_length a.L h8).wk.wk.wk.wk.wk.wk.wk
  have hW : context unitContext cutoff y a.L ⊢[PRAAx] le (length (list c)) M :=
    le_trans (short c _ (compact_count c lift a.late)) (le_add_right _ _)
  ipra_rcases horizontal c.J c.T M (list c) hT hW as ⟨_,_,_,left,_⟩
  have low := (vertical c.J c.T M (list c) hT hW).andE₁
  exact contradiction c a.K a.κ a.Pw a.B hT lift a.late a.table a.upper
    (count_in_context cutoff y a.L _ _ _ hn hy a.lengthPaid left low)

theorem rh_of_shifted_estimates (a : Inputs cutoff) (b : Inputs (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_high_stage_cut a.L b.L (length_paid _ _ _ a.lengthPaid) (length_paid _ _ _ b.lengthPaid)
    (high_cut _ a hn) (high_cut _ b (le_trans hn cutoff_le_double))

#print axioms contradiction
#print axioms high_cut
#print axioms rh_of_shifted_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionShiftEndpoint
