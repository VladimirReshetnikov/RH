import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadEstimate

/-! Use the unspent shift to clear denominators of the transposed series after summation. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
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
open ReplayLinear (grid_room agreement_of_local replay_tests multiplier)
open SiteRead (unitInput local_agreement labels)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

variable (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

/-- Enlarging the grid also increases the available lift precision. -/
theorem budget_estimate_at (E V G Z W w : PTm 1) (L : PTm 2)
    (lab : labels a.records a.m a.Q ∈ theory M x)
    (shape : setup (records a.records E V G Z a.m a.Q b) a.records a.Q ∈ theory M x)
    (J : PTm 1) :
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
    let P := H + VectorGrid.depth (succ H + guardDigits a.p F J) J zero
    let f := MinorBudget.total MinorBudget.chargeBody a.records W V a.Q
    le (gridWidth a b T d) J ∈ theory M x →
    le f u ∈ theory M x →
    nonzero (entry R i) ∈ theory M x →
    scaledRows a (theory M x) (succ P) (network a (succ P) W b (unitInput a b)) U b S Y r J (pw a.p (monus u f)) L →
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T S Y r d A U R F u H P f high paid hq it
  let X := unitInput a b
  let M₀ := network a (succ P) W b X
  let Z₀ := multiplier a (succ P) b W V u
  let B := ReplayLinear.twist a.p a.degree a.S (succ P) Z₀ (substitution a (succ P) b d M₀ U)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have layout := close (maximal M x) (prepend shape nil)
    (ReplaySource.stacked_layout a.records E V G Z a.m a.Q b (item (prepend shape nil) 0))
  have ctx := prepend high nil
  have room := close (maximal M x) ctx (lt_of_lt_of_le (grid_room a b T d) (item ctx 0))
  have wide : le (extent a T d) J ∈ theory M x := close (maximal M x) ctx
    (le_trans (le_add_right _ _) (item ctx 0))
  have enough := close (maximal M x) nil (le_succ_self P)
  have eq := agreement_of_local a g P b E V G Z X d hp ok shape
    (local_agreement a g P E V G Z b d hp hb ok lab shape)
  refine VectorGrid.derivative_estimate a g hp D I C hI hs perm lim b hb ok i hi fits
    S Y r w A r U L hq layout J wide ⟨B,?_,?_⟩
  · have low := close (maximal M x) nil
      (le_trans (VectorGrid.depth_lower (succ H + guardDigits a.p F J) J zero)
        (le_trans (le_add_left _ H) (le_succ_self P)))
    exact replay_tests a g _ P W b X E V G Z u J hp hb shape (MinorSite.valid_in_model a g ok)
      paid low wide room eq
  · exact scaled_twist_rows a g H (succ P) M₀ U b S Y r J (a.commonFactor (succ P) b)
      (pw a.p (monus u f)) L hp layout it room enough

theorem budget_estimate (E V G Z W w : PTm 1) (L : PTm 2)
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
    let f := MinorBudget.total MinorBudget.chargeBody a.records W V a.Q
    le f u ∈ theory M x →
    nonzero (entry R i) ∈ theory M x →
    scaledRows a (theory M x) (succ P) (network a (succ P) W b (unitInput a b)) U b S Y r J (pw a.p (monus u f)) L →
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T S Y r d A U R F u H J P f
  have nil : Uses (theory M x) [] := by simp [Uses]
  exact budget_estimate_at a g hp D I C hI hs perm lim b hb ok i hi fits E V G Z W w L lab shape J
    (close (maximal M x) nil (le_refl J))

#print axioms budget_estimate_at
#print axioms budget_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
