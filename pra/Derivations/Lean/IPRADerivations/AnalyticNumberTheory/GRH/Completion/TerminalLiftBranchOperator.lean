import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchReader
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSeedGain

/-! # Projection bound at the last observation

The last rank is positive so the initial change of dimension has
no effect here. Read the scaled adjoint on the same observation as
the chain. The trace must have the width of the lower diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (initial_dim_at initialDim squaredGain subst_squaredGain)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArithmetic (select_one)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGramProducer (ratio)
open TerminalLiftCredit (adjusted levelWidth widthProgram width_read queryReader)
open TerminalLiftPayload.Family (info observationInput read)
open TerminalRateBudget (scale)
open TerminalRateCeiling (top bottom)
open TerminalRateJetPrice (diagramClocks)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B I M L : PTm 1)

theorem last_width (W τ a J R i j h U w : PTm 1)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let y := (adjusted s x t B I M L).y
    let o := observationInput τ a x J R y i j h U w
    Γ ⊢[PRAAx] inst2 (initialDim widthProgram (queryReader W)) (nearRank x) o ≐
      levelWidth s x t (nearRank x) := by
  intro y o
  have hk : Γ ⊢[PRAAx] le one (nearRank x) := pw_one_le Common.one_le_two _
  rw [initial_dim_at]
  exact (select_one _ _ _ (Common.sg_of_one_le hk)).eqTrans
    (width_read s x t B I M L (nearRank x) τ a J R i j h U w src six large)

theorem projection_gain (v mask Y : PTm 1) (H c : PTm 2)
    (W τ a i j h U : PTm 1) (d : Data 1) (A T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t I M L)
    (hy : Γ ⊢[PRAAx] le (divisor s x t I) Y)
    (rows : Γ ⊢[PRAAx] d.rows ≐ lowerWidth s x t mask) :
    let p := adjusted s x t B I M L
    let J := scale p.H v
    let w := info d A T (var 0)
    let o := observationInput τ a x J (p.E*p.F) p.y i j h U w
    let F := read (projection s x t mask Y H c) i j h U w
    Γ ⊢[PRAAx] squaredGain F d.rows (inst2 (initialDim widthProgram (queryReader W)) p.k o)
      (ratio (top J (p.output v)) (bottom J (p.output v))) := by
  intro p J w o F
  have dim : Γ ⊢[PRAAx] inst2 (initialDim widthProgram (queryReader W)) p.k o ≐
      levelWidth s x t (nearRank x) :=
    last_width s x t B I M L W τ a J (p.E*p.F) i j h U w srcF six (le_trans (le_add_right _ _) large)
  have eq := projection_read s x t mask Y H c d A T U i j h (Γ := Γ)
  ipra_rw [rows,dim,eq] using [subst_squaredGain]
  exact adjoint_output s x t B I M L v Y (read H i j h U w) (read c i j h U w) _ _ _
    srcF srcG six large hB mesh clocks hy (branch_gram s x t mask)

#print axioms last_width
#print axioms projection_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
