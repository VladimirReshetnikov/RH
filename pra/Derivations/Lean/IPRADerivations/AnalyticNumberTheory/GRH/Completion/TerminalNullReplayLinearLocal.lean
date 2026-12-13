import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearPaired
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateRaw

/-! Use the completed local interpolation rows and choose a width containing both polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianRationalHorner (qmul)
open SourceEvaluation (determinantSum fillings extent)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def localAgreement (Ω : Set (Fm PTm 1)) (P b T X d : PTm 1) : Prop :=
  ∀ z : PTm 1, SourceEvaluation.replayAgreement a P b T (inputs a (succ P) b X d z) d z ∈ Ω

theorem agreement_of_local (g : Generated M x) (P b E V G C X d : PTm 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (shape : setup (records a.records E V G C a.m a.Q b) a.records a.Q ∈ theory M x) :
    let T := records a.records E V G C a.m a.Q b
    localAgreement a (theory M x) P b T X d → agreement a (theory M x) P b T X d := by
  intro T h z l hl
  have sites := MinorSite.valid_in_model a g ok
  have ctx := prepend hp (prepend hl (prepend shape (prepend sites (prepend (h z)
    (by simp [Uses] : Uses (theory M x) [])))))
  exact close (maximal M x) ctx
    (SourceEvaluation.interpolate_records a P b l E V G C (inputs a (succ P) b X d z) d z
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4))

def gridWidth (b T d : PTm 1) :=
  extent a T d + succ (pw (succ d) (volume a.Q b a.m) * d * slotCount a.Q b)

theorem grid_room (b T d : PTm 1) :
    Γ ⊢[PRAAx] lt (pw (succ d) (volume a.Q b a.m) * d * slotCount a.Q b) (gridWidth a b T d) :=
  le_add_left _ _

#print axioms agreement_of_local
#print axioms grid_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
