import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearReadings

/-! Separate the unscaled determinant identity from the choice of row charges and comparison point. -/

set_option autoImplicit false
set_option maxHeartbeats 1290000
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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def agreement (Ω : Set (Fm PTm 1)) (P b T X d : PTm 1) : Prop :=
  ∀ z l : PTm 1, lt l a.degree ∈ Ω →
    qAgrees a.p (succ P) (visibleNat (entry (raw a (succ P) b T X d z) l))
      (determinantSum a P b l T b d z) ∈ Ω

theorem replay_tests (g : Generated M x) (k P W b X E V G C u J : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G C a.m a.Q b) a.records a.Q ∈ theory M x)
    (ok : MinorSite.valid a.records a.Q ∈ theory M x)
    (paid : le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) u ∈ theory M x)
    (leP : le k (succ P) ∈ theory M x) :
    let T := records a.records E V G C a.m a.Q b
    let r := width a.records a.Q
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let d := traceHeightSum Y r r
    let A := multiplier a (succ P) b W V u
    let R := network a (succ P) W b X
    let U := volume a.Q b a.m
    let B := twist a.p a.degree a.S (succ P) A (substitution a (succ P) b d R U)
    le (extent a T d) J ∈ theory M x →
    lt (pw (succ d) U * d * slotCount a.Q b) J ∈ theory M x →
    agreement a (theory M x) P b T X d →
    VectorGrid.tests a (theory M x) k P b S Y r (fillings T a.records a.Q) r B J (pw a.p u) := by
  intro T r S Y d A R U B wide room eq
  let F := fillings T a.records a.Q
  refine twist_vector_tests a g hp k P b S Y r F r A R U J (pw a.p u) room leP ?_
  intro l hl
  let z := VectorGrid.point a k P b l S Y r F r B J (pw a.p u)
  exact compare_point a g P W b X E V G C u J z l hp hb shape ok hl paid wide (eq z l hl)

#print axioms replay_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
