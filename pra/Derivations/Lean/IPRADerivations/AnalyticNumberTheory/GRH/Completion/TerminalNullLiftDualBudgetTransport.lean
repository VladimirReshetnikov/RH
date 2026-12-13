import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayPaidMultiple

/-! Apply the common factor and the remaining scalar before passing to row-specific precision. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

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
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (coefficient)
open GaussianRationalHorner (qzero)
open ReplayLinear (network gridWidth localAgreement dualTest)
open RationalDeterminantPrimeIntegral (integral)
open LiftDual (dualMatrix flipMatrix subst_flipMatrix adjoint_flip pairing)
open ReplayLinear (commonOrder axis duality dualColumn multiplicity substitution)
open MinorSubst (degreeWord subst_degreeWord)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open VectorJet (rowVector)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem scaled_twist_rows (g : Generated M x) (H P R U b S V r J A c : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (layout : slotLayout a.Q b S V r ∈ theory M x)
    (it : scaledRows a (theory M x) P R U b S V r J c G) :
    let d := traceHeightSum V r r
    let T := jetFunctional d U G
    let Z := scalarVector (pw a.p (succ P)) a.degree c A
    let B := ReplayLinear.twist a.p a.degree a.S P Z (substitution a P b d R U)
    lt (pw (succ d) U * d * slotCount a.Q b) J ∈ theory M x →
    le (H + VectorGrid.depth (succ H + guardDigits a.p T J) J zero) P ∈ theory M x →
    VectorJet.rows a (theory M x) b S V r T B J := by
  intro d T Z B wide enough
  refine ReplayLinear.rows_of_common a b S V r T B J hp ?_
  intro i hi live degree
  have z := scaled_row a g H P R U b S V r J c i G hp layout it hi live degree wide enough
  have ctx := prepend hp (prepend degree (prepend wide (prepend enough (prepend z
    (by simp [Uses] : Uses (theory M x) [])))))
  have hk := ReplayLinear.common_order_room a.p d U (slotCount a.Q b) i J H P T
    (item ctx 1) (item ctx 2) (item ctx 3)
  let m := multiplicity d (slotCount a.Q b) i
  let K := commonOrder a.p d J T
  have van := ReplayLinear.paid_twist_multiple a.p a.degree a.S P A c m K J i T
    (substitution a P b d R U) (item ctx 0) (a.positive (item ctx 0)) hk (item ctx 4)
  exact close (maximal M x) ctx van

#print axioms scaled_twist_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
