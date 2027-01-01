import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianInitialRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftDiagramProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftReadShape

/-! # Choosing the projection at each stage of the lift

The initial width is supplied by the source query. Use the identity
there. At positive levels read the projection for the same diagram
that determines the dimension of the loop value. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg_zero)
open FinalLevelPlaceCount (fullCount)
open GaussianMatrixEnergy (initialDim initial_dim_at)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open RationalArithmetic (select_one select_zero)
open SpreadCodedMatrixAlgebra (matId subst_matId)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagramReader (flagSpace projection projection_at)
open TerminalLiftPayload.Family (observationInput)
open TerminalRateDiagramRows (edgeRank blockWidth rowProgram)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)} (size : PTm 2)

def levelProjector := initialDim (projection rowProgram) (matId size)

def incomingProjection (s : Inputs) (x t j : PTm 1) :=
  flagSpace (incoming s x t j) (fullCount s.leftModulus x) (edgeRank s x t j) (blockWidth s x t)

theorem levelProjector_zero (o : PTm 1) :
    Γ ⊢[PRAAx] inst2 (levelProjector size) zero o ≐ matId (inst2 size zero o) := by
  unfold levelProjector
  rw [initial_dim_at]
  refine (select_zero _ _ _ sg_zero).eqTrans ?_
  rw [inst2,subst_matId]
  exact .eqRefl _

theorem incoming_read (s : Inputs) (x t B I M L j T a J D l q h U v : PTm 1)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let y := (adjusted s x t B I M L).y
    Γ ⊢[PRAAx] inst2 (projection rowProgram) j (observationInput T a x J D y l q h U v) ≐
      incomingProjection s x t j := by
  let z := data s x t B zero
  let P := adjusted s x t B I M L
  have split := (TerminalGainArchPlacePartition.cofinal s x t large src.andE₁ six).andE₂
  exact projection_at rowProgram j T a x J D z.rank (auxiliaryRank x) (x*z.base) z.base
    (offWeight x z.far z.base) M L P.E (periodAt s x t I M L + extraPeriod s x L) l q h U v split

theorem projector_read (s : Inputs) (x t B I M L j T a J D l q h U v : PTm 1)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] le one j) :
    let y := (adjusted s x t B I M L).y
    Γ ⊢[PRAAx] inst2 (levelProjector size) j (observationInput T a x J D y l q h U v) ≐
      incomingProjection s x t j := by
  dsimp only [levelProjector]
  rw [initial_dim_at]
  refine (select_one _ _ _ (Common.sg_of_one_le hj)).eqTrans ?_
  exact incoming_read s x t B I M L j T a J D l q h U v src six large

#print axioms levelProjector_zero
#print axioms incoming_read
#print axioms projector_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
