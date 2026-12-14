import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductExpansion

/-! Supply the derivative estimate from word expansions of just the live columns, one lift coordinate at a time. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_associative multiply_congr multiply_commutative multiply_add multiply_negative add_congr)
open RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_normalize sDivisible_mono sDivisible_congr
  sDivisible_multiply sDivisible_congr_exp)
open LiftDual (integral_of_cleared_agreement pairing pairing_agrees columnAt clearing scaleAt)
open ReplayLinear (commonOrder common_scale_order)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ReplayLinear (needed network tariffsAt)
open SiteRead (unitInput)
open LiftDual (dualMatrix gradedRows)
open MinorSubst (volume)
open TerminalJetExponential (scales)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (coefficient)
open GaussianRationalHorner (qzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- Each live output and lift coordinate can use its own word expansion. -/
def expandedRows (Ω : Set (Fm PTm 1)) (H b S Y r J D I : PTm 1) (G : PTm 2) : Prop :=
  let d := traceHeightSum Y r r
  ∀ i : PTm 1, lt i (slotTerms b S Y r) ∈ Ω →
    (coefficient (slotFilling b S Y r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i (slotCount a.Q b)) (slotCount a.Q b) ≐ d) ∈ Ω →
    ∀ l : PTm 1, lt l a.degree ∈ Ω →
      ∃ V L : PTm 1, columnExpansion a H b D I d i J l V L G ∈ Ω

theorem graded_of_expansions (H b S Y r J D I C : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (hb : le b a.N ∈ theory M x) (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (h : expandedRows a (theory M x) H b S Y r J D I G) :
    gradedRows a (theory M x) H b S Y r J D I G := by
  intro i hi live deg l hl
  obtain ⟨V,L,eq⟩ := h i hi live deg l hl
  have nil : Uses (theory M x) [] := by simp [Uses]
  have tail := prepend perm (prepend lim (prepend hl (prepend eq nil)))
  have u := prepend hp (prepend hI (prepend hs (prepend hb tail)))
  exact close (maximal M x) u (expansion_integral a H b D I C (traceHeightSum Y r r) i J l V L G
    (item u 0) (item u 1) (item u 2) (item u 3) (item u 4) (item u 5) (item u 6) (item u 7))

#print axioms graded_of_expansions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
