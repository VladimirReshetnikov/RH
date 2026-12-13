import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualEstimate

/-! Use the canonical unit input for the derivative estimate. Only the transposed pairings require an integrality proof. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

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
open LiftDual (integralRows integral_estimate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem local_agreement (g : Generated M x) (P E V G Z b d : PTm 1) (hp : prime a.p ∈ theory M x)
    (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (lab : labels a.records a.m a.Q ∈ theory M x)
    (shape : setup (records a.records E V G Z a.m a.Q b) a.records a.Q ∈ theory M x) :
    localAgreement a (theory M x) P b (records a.records E V G Z a.m a.Q b) (unitInput a b) d := by
  intro z
  have sites := MinorSite.valid_in_model a g ok
  have ctx := prepend hp (prepend hb (prepend shape (prepend sites (prepend lab
    (by simp [Uses] : Uses (theory M x) [])))))
  exact close (maximal M x) ctx (replay_agreement a P E V G Z b d z
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4))

variable (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem canonical_estimate (E V G Z W w : PTm 1) (L : PTm 2)
    (lab : labels a.records a.m a.Q ∈ theory M x)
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
    integralRows a (theory M x) (succ P) (network a (succ P) W b (unitInput a b)) U b S Y r J L →
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T S Y r d A U R F u H J P charge hq it
  exact integral_estimate a g hp D I C hI hs perm lim b hb ok i hi fits E V G Z W w L
    shape charge hq ⟨unitInput a b, local_agreement a g P E V G Z b d hp hb ok lab shape, it⟩

#print axioms local_agreement
#print axioms canonical_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
