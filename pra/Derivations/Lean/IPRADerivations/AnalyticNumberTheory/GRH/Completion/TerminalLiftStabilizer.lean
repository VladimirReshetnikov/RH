import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMarkedStabilizer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLookup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftNormGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRankFamily

/-! # Freeness of the selected ordinary level through rank X⁷

Keep the conjugacy of the principal factor in the data. The norm
identities alone, used for counting, would not identify its trace
adjoint. All bounds are obtained before choosing the rank. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (atLevel trace_basis_at_level rankRows movingPoint)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalDoubleCoset (freeData stabilizer_at accepts threeMarks)
open RationalMatrixAlgebra (matEq identityMat)
open RationalStarAlgebraTraceForm (basisTraceGram)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)
open TerminalRateSelected (certified)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (X t : PTm 1)

def selectedFreeData (J : PTm 1) :=
  let T := atLevel s.twist X
  let h := two*fullCount (num 18480) X
  let A := principalFactor s X t
  let B := extraFactor s X t J
  freeData T.E T.a T.C h (firstLevelPrime s X t) (secondLevelPrime s X t)
    (level s X t J) A.action A.bar B.action B.bar (pw X (num 7))

theorem selected_free_data (w J : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    Γ ⊢[PRAAx] selectedFreeData s X t J := by
  have data := selected_matrices s X t w J orig res cert
  unfold selectedMatrices at data
  ipra_rcases data as ⟨hp,hq,ltpq,hn,ab,cd,cg,_⟩
  have gap := selected_norm_gap s X t w J _ orig srcF srcG large cert (le_refl _)
  exact ipra_and [trace_basis_at_level s.twist X res,hp,hq,ltpq,hn,ab,cd,cg,gap]

theorem selected_stabilizer (J : PTm 1) {L : PTm 2} {U D i γ : PTm 1}
    (data : Γ ⊢[PRAAx] selectedFreeData s X t J)
    (cap : Γ ⊢[PRAAx] le U (pw X (num 7)))
    (point : Γ ⊢[PRAAx] movingPoint L s.twist X U D i)
    (fixes : let T := atLevel s.twist X
      let h := two*fullCount (num 18480) X
      let rows := rankRows X (firstLevelPrime s X t) (secondLevelPrime s X t) (level s X t J)
        U (principalFactor s X t).bar (extraFactor s X t J).bar
      Γ ⊢[PRAAx] accepts (.rows threeMarks) L T.E T.a (basisTraceGram T.E T.C h) U h D rows γ i i) :
    let m := U*(two*fullCount (num 18480) X)
    Γ ⊢[PRAAx] matEq γ (identityMat m) m m := by
  unfold selectedFreeData at data
  exact stabilizer_at data cap point fixes

#print axioms selected_free_data
#print axioms selected_stabilizer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
