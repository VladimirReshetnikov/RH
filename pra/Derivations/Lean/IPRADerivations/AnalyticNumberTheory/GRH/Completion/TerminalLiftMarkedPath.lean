import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMarkedAccuracy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftReadProjection

/-! # Computing the observation input from the lift paths

The query determines the projection at every positive level. If
the local tests hold, the final sum is fixed by the source flag
projection. Reading its marked rows supplies the input coordinates
without a separate choice of coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 75000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixColumn (column)
open GaussianRationalRightMapRank (subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadMatrixTrace (subst_same)
open TerminalCoefficientColumn (observations)
open TerminalLiftCredit (adjusted levelWidth levelProjector incomingProjection queryReader projector_read)
open TerminalLiftKernel (Program)
open TerminalLiftPayload (rates)
open TerminalLiftPayload.Family (info read observationInput)
open TerminalRateBudget (scale)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B I K L v : PTm 1) (ε : PTm 2)

theorem path_coordinates (Z : Program) (size : PTm 2) (o k : PTm 1)
    (width : Γ ⊢[PRAAx] Z.width o k ≐ levelWidth s x t (nearRank x))
    (last : Γ ⊢[PRAAx] inst2 (levelProjector size) k o ≐ incomingProjection s x t (nearRank x))
    (paths : Γ ⊢[PRAAx] Z.carriesAll (levelProjector size) o k) :
    Γ ⊢[PRAAx] sourceCoordinates s x t (Z.sum o k) (readSource s x t (Z.sum o k) one) one := by
  have fixed := Z.sum_atLevel _ paths
  dsimp only [Program.atLevel] at fixed
  ipra_rw [width,last] at fixed using [subst_same,subst_rightMap]
  exact readSource_fixed s x t _ one fixed

theorem marked_path_accurate (W : PTm 1) (P : Program) (profile : Data 1)
    (A T U V i j h τ a : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] lt a profile.support) :
    let d := markedTrace s x t profile
    let p := adjusted s x t B I K L
    let J := scale p.H v
    let F := projected s x t B I K L v ε W d.rows P
    let w := info d A T (var 0)
    let o := observationInput τ a x J (p.E*p.F) p.y i j h U w
    let Z := F.program.singleJet.withRates rates
    let e := read ε i j h U w
    let C := readSource s x t (Z.sum o p.k) one
    (Γ ⊢[PRAAx] Z.carriesAll (levelProjector (queryReader W)) o p.k) →
    (Γ ⊢[PRAAx] column (observations V d.degree i d.coordinates d.support) a
      (branchCoordinates s x t I e C d.coordinates one) d.coordinates) →
    (Γ ⊢[PRAAx] accurate F d A T U V i j h τ a p.k x J (p.E*p.F) p.y) := by
  intro d p J F w o Z e C paths output
  refine marked_accurate s x t B I K L v ε W P profile A T U V i j h τ a C
    srcF srcG six large hB ha ?_ output
  have width : Γ ⊢[PRAAx] Z.width o p.k ≐ levelWidth s x t (nearRank x) :=
    last_width s x t B I K L W τ a J (p.E*p.F) i j h U w srcF six large
  have last := projector_read (queryReader W) s x t B I K L (nearRank x) τ a J (p.E*p.F)
    i j h U w srcF six large (pw_one_le Common.one_le_two _)
  exact path_coordinates s x t Z (queryReader W) o p.k width last paths

#print axioms path_coordinates
#print axioms marked_path_accurate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
