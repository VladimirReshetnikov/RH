import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTableTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralTheory

/-! It suffices to prove integrality of the pairings with the actual transposed linear substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1830000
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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def integralRows (Ω : Set (Fm PTm 1)) (P R U b S V r J : PTm 1) (G : PTm 2) : Prop :=
  let d := traceHeightSum V r r
  let B := dualMatrix a P R U b d
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i (slotCount a.Q b)) (slotCount a.Q b) ≐ d) ∈ Ω →
    ∀ l : PTm 1, lt l a.degree ∈ Ω →
      integral a.p (pairing d U i G B J (var 0) l) ∈ Ω

theorem dual_of_integral (g : Generated M x) (P R U b S V r J : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (layout : slotLayout a.Q b S V r ∈ theory M x)
    (it : integralRows a (theory M x) P R U b S V r J G) :
    let d := traceHeightSum V r r
    dualTest a (theory M x) P R U b S V r J (jetFunctional d U G) (dualMatrix a P R U b d) := by
  intro d
  refine dual_test (fun _ => LiftDual.transpose) a P R U b S V r J (jetFunctional d U G) hp layout ?_
  intro i hi live degree
  exact dual_column_zero g a.p a.degree d U i J G (dualMatrix a P R U b d) hp (it i hi live degree)

variable (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem integral_estimate (E V G Z W w : PTm 1) (L : PTm 2)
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
      integralRows a (theory M x) (succ P) (network a (succ P) W b X) U b S Y r J L) →
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T S Y r d A U R F u H J P charge hq tests
  obtain ⟨X,interp,it⟩ := tests
  have ctx := prepend shape (by simp [Uses] : Uses (theory M x) [])
  have layout := close (maximal M x) ctx
    (ReplaySource.stacked_layout a.records E V G Z a.m a.Q b (item ctx 0))
  let B := network a (succ P) W b X
  exact ReplayLinear.dual_estimate a g hp D I C hI hs perm lim b hb ok i hi fits
    E V G Z W w L shape charge hq
    ⟨X,interp,dualMatrix a (succ P) B U b d,dual_of_integral a g (succ P) B U b S Y r J L hp layout it⟩

#print axioms dual_of_integral
#print axioms integral_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
