import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearRecord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardDual

/-! Suffice with a transpose on degree words and vanishing of its weighted columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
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

theorem test_of_dual (g : Generated M x)
    (H P R U b S V r J : PTm 1) (T : PTm 2) (C : PTm 3)
    (hp : prime a.p ∈ theory M x)
    (wide : lt (pw (succ (traceHeightSum V r r)) U * traceHeightSum V r r * slotCount a.Q b)
      J ∈ theory M x)
    (enough : le (H + VectorGrid.depth (succ H + guardDigits a.p T J) J zero) P ∈ theory M x)
    (test : dualTest a (theory M x) P R U b S V r J T C) :
    commonTest a (theory M x) P R U b S V r J T := by
  have rows := common_rows_of_dual a g H P R U b S V r J T C hp wide enough test
  intro i hi live degree
  have ctx := prepend hp (prepend degree (prepend wide (prepend enough (prepend (rows i hi live degree)
    (by simp [Uses] : Uses (theory M x) [])))))
  have hk := common_order_room a.p (traceHeightSum V r r) U (slotCount a.Q b) i J H P T (item ctx 0)
    (item ctx 1) (item ctx 2) (item ctx 3)
  exact close (maximal M x) ctx
    ((scaled_pulled a.p a.degree a.S P R (traceHeightSum V r r) U (slotCount a.Q b)
      i _ J T (item ctx 0) hk (item ctx 2)).eqSymm.eqTrans (item ctx 4))

variable (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem dual_estimate (E V G Z W w : PTm 1) (L : PTm 2)
    (shape : setup (records a.records E V G Z a.m a.Q b) a.records a.Q ∈ theory M x) :
    let T := records a.records E V G Z a.m a.Q b
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let r := width a.records a.Q
    let d := traceHeightSum Y r r
    let A := fillings T a.records a.Q
    let U := volume a.Q b a.m
    let R := a.changedRow A r d U L
    let F := jetFunctional d U L
    let u := a.shift D I d w
    let H := rowOrder a.p u (clearRow R a.words) i
    let J := gridWidth a b T d
    let P := H + VectorGrid.depth (succ H + guardDigits a.p F J) J zero
    le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) w ∈ theory M x →
    nonzero (entry R i) ∈ theory M x →
    (∃ X : PTm 1, localAgreement a (theory M x) P b T X d ∧
      ∃ B : PTm 3, dualTest a (theory M x) (succ P) (network a (succ P) W b X) U b S Y r J F B) →
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T S Y r d A U R F u H J P charge hq tests
  obtain ⟨X,interp,B,test⟩ := tests
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend charge nil
  have paid : le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) u ∈ theory M x :=
    close (maximal M x) ctx (le_trans (item ctx 0) (le_add_left _ _))
  refine record_estimate a g hp D I C hI hs perm lim b hb ok i hi fits E V G Z w L shape hq
    ⟨W,X,paid,interp,?_⟩
  exact test_of_dual a g H (succ P) _ U b S Y r J F B hp
    (close (maximal M x) nil (grid_room a b T d)) (close (maximal M x) nil (le_succ_self P)) test

#print axioms test_of_dual
#print axioms dual_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
