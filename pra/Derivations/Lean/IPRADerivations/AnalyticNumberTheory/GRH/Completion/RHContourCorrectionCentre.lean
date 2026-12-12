import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionPath

/-! Read the corrected chart at its centre before taking the next
step. The entire finite correction is charged to the bounded part,
so this read needs no sign test on a truncated polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ActualScheduleClock (degreeProgram)
open ChartDictionaryGerms (sum_length sum_canonical sum_evaluation)
open ChartRecentringGuard (constantCap)
open FinitePolePilotChain (disk_cap_at)
open GaussianPositiveRealArithmetic (positive positive_zero)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded qsub)
open OneBlockNodesStage (stageDemand stageK)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RHContourCorrectionChart (chart size disk)
open RHContourCorrectionPath (program guards)
open RHContourRealClocks (extra)
open ScheduleGuardsHorizon (final_le_horizon horizon_antitone horizon_at_step degree_succ_quo)
open ZeroFreeModelChart (zero_free_chart_length)

variable {n : ℕ} {Γ : List (Fm PTm n)} (K rb f r R S μ Q d : PTm 1) (ctr : PTm 2)
  (g : Grid) (c : PTm 1)

def correction (Q d : PTm 1) (t p x : PTm n) :=
  evaluate (chart (inst1 Q x) (inst1 d x) t (inst3 degreeProgram t p x)) qzero

private theorem at_precision (T P x A B F M V A0 AR t p : PTm n)
    (fixed : Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR)
    (ht : Γ ⊢[PRAAx] le t T) (late : Γ ⊢[PRAAx] le P p)
    (ord : Γ ⊢[PRAAx] le p (ActualScheduleAssembly.initialDemand (constantCap c) (extra g c) T P x)) :
    let e := inst3 degreeProgram t p x
    let Z := inst3 (program K rb f r R S μ Q d ctr) t p x
    let G := inst3 (RHContourRealModelGerms.program K rb f r R S μ ctr) t p x
    Γ ⊢[PRAAx] length Z ≐ succ e ⋏ canonicalCoefficients Z e (succ e) ⋏
      (evaluate Z qzero ≐ qsub (evaluate G qzero) (qsub qzero (correction Q d t p x))) ⋏
      positive qzero ⋏ bounded (correction Q d t p x) (A+A*two) one := by
  intro e Z G
  unfold guards at fixed
  ipra_rcases fixed as ⟨_,hQ,outer,budget,_,degree⟩
  have hp : Γ ⊢[PRAAx] le (num 5) p := by
    ipra_le! with [budget,late] using [RHContourCorrectionProgram.floor]
  have hd : Γ ⊢[PRAAx] le e (inst1 d x) :=
    le_congr (.eqRefl _) degree (Order.le_of_lt_succ (le_congr (degree_succ_quo t p x hp).eqSymm
      (degree_succ_quo zero _ x (le_trans hp ord)).eqSymm (Division.quo_mono (.eqRefl _) ord)))
  have hG : Γ ⊢[PRAAx] length G ≐ succ e := by
    simp only [G,RHContourRealModelGerms.program_at]
    exact zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _
  have small := disk _ _ T t e A hQ ht hd outer
  simp only [Z,program,RHContourCorrectionProgram.read]
  refine .andI (sum_length _ _ _) (.andI (sum_canonical _ _ _ _)
    (.andI ((sum_evaluation _ _ _ _ hG (size _ _ _ _)).eqTrans ?_)
      (.andI positive_zero (disk_cap_at _ _ _ _ _ qzero small (by ipra_bound_arith)))))
  ipra_gauss_eq using [G,correction,e]

theorem read (T P x A B F M V A0 AR t : PTm n)
    (fixed : Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR)
    (ht : Γ ⊢[PRAAx] lt t T) :
    let p := ap3 (stageDemand g c) t (stageK g c T P t x) x
    let e := inst3 degreeProgram t p x
    let Z := inst3 (program K rb f r R S μ Q d ctr) t p x
    let G := inst3 (RHContourRealModelGerms.program K rb f r R S μ ctr) t p x
    Γ ⊢[PRAAx] length Z ≐ succ e ⋏ canonicalCoefficients Z e (succ e) ⋏
      (evaluate Z qzero ≐ qsub (evaluate G qzero) (qsub qzero (correction Q d t p x))) ⋏
      positive qzero ⋏ bounded (correction Q d t p x) (A+A*two) one := by
  intro p
  have lower := final_le_horizon (Γ := Γ) (constantCap c) (extra g c) T P t x
  have upper := horizon_antitone (Γ := Γ) (constantCap c) (extra g c) T P x zero t (zero_le _)
  have change := horizon_at_step (stageDemand g c) T P t x ht
  have late := le_congr (.eqRefl _) change lower
  have ord := le_congr change (.eqRefl _) upper
  exact at_precision K rb f r R S μ Q d ctr g c T P x A B F M V A0 AR t p fixed (le_of_lt ht) late ord

theorem last (T P x A B F M V A0 AR : PTm n)
    (fixed : Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR) :
    let e := inst3 degreeProgram T P x
    let Z := inst3 (program K rb f r R S μ Q d ctr) T P x
    let G := inst3 (RHContourRealModelGerms.program K rb f r R S μ ctr) T P x
    Γ ⊢[PRAAx] length Z ≐ succ e ⋏ canonicalCoefficients Z e (succ e) ⋏
      (evaluate Z qzero ≐ qsub (evaluate G qzero) (qsub qzero (correction Q d T P x))) ⋏
      positive qzero ⋏ bounded (correction Q d T P x) (A+A*two) one := by
  exact at_precision K rb f r R S μ Q d ctr g c T P x A B F M V A0 AR T P fixed (le_refl _)
    (le_refl _) (final_le_horizon _ _ _ _ _ _)

#print axioms read
#print axioms last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionCentre
