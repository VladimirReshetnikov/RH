import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteNetwork

/-! Use one twisted substitution for the interpolation and all guarded derivative rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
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

theorem paired_tests (g : Generated M x) (H P W b X E V G C u J : PTm 1) (L : PTm 2)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (ok : a.valid (theory M x))
    (shape : setup (records a.records E V G C a.m a.Q b) a.records a.Q ∈ theory M x)
    (paid : le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) u ∈ theory M x)
    (enough : le (H + VectorGrid.depth (succ H + guardDigits a.p L J) J zero) P ∈ theory M x) :
    let T := records a.records E V G C a.m a.Q b
    let r := width a.records a.Q
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let d := traceHeightSum Y r r
    let U := volume a.Q b a.m
    let R := network a (succ P) W b X
    let k := succ H + guardDigits a.p L J
    le (extent a T d) J ∈ theory M x →
    lt (pw (succ d) U * d * slotCount a.Q b) J ∈ theory M x →
    agreement a (theory M x) P b T X d →
    testAt a (theory M x) (succ P) R U b S Y r J L →
    ∃ B : PTm 3, VectorGrid.tests a (theory M x) k P b S Y r (fillings T a.records a.Q)
      r B J (pw a.p u) ∧ VectorJet.rows a (theory M x) b S Y r L B J := by
  intro T r S Y d U R k wide room eq test
  let A := multiplier a (succ P) b W V u
  let B := substitution a (succ P) b d R U
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend enough nil
  have big := close (maximal M x) ctx (le_trans (item ctx 0) (le_succ_self P))
  have low := close (maximal M x) ctx (le_trans (VectorGrid.depth_lower k J zero)
    (le_trans (le_add_left _ _) (le_trans (item ctx 0) (le_succ_self P))))
  have hF := close (maximal M x) (prepend hp nil) (a.positive (item (prepend hp nil) 0))
  refine ⟨twist a.p a.degree a.S (succ P) A B,
    replay_tests a g k P W b X E V G C u J hp hb shape (MinorSite.valid_in_model a g ok)
      paid low wide room eq,?_⟩
  exact twist_rows a H U b S Y r J A (succ P) L B hp hF room big
    (rows_of_test_at a H (succ P) R U b S Y r J L hp room big test)

#print axioms paired_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
