import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripSum

/-! A positive partner digit supplies a source edge with exactly the requested charge. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Combinatorics.Multinomial (lower_charge)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingKronecker (totalDegree)
open TerminalJetExponential (scales)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open ReplayLinear (fromEdge fromSum couplingAt couplingPriceAt gradesAt transposeInput tariffsAt)
open GradeBudget (partner)
open MinorSubst (degreeWord)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def predecessor (b d j v : PTm 1) :=
  degreeCounts (succ d) (monus j (pw (succ d) v)) (slotCount a.Q b)

theorem from_partner (H b I e s r d j v l G z c : PTm 1)
    (he : lt e a.r ∈ theory M x) (hs : lt s a.Q ∈ theory M x)
    (hr : lt r b ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (hj : lt j (pw (succ d) (slotCount a.Q b)) ∈ theory M x)
    (deg : (totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐
      succ (pw a.p (entry a.edges e))) ∈ theory M x)
    (hg : le (coefficientCharge a b I d j) G ∈ theory M x)
    (hv : lt v (slotCount a.Q b) ∈ theory M x)
    (pos : le one (entry (degreeCounts (succ d) j (slotCount a.Q b)) v) ∈ theory M x)
    (eq : (rem z a.p ≐ rem (c * couplingAt a H b e s r (predecessor a b d j v) v l) a.p) ∈ theory M x) :
    fromEdge a (theory M x) H b I G z := by
  refine ⟨e,s,r,predecessor a b d j v,v,l,c,he,hs,hr,hv,hl,?_,?_,eq⟩
  · have u := prepend hj (prepend hv (prepend pos (prepend deg (by simp [Uses] : Uses (theory M x) []))))
    exact close (maximal M x) u (lower_degree _ _ _ _ _ (Common.one_le_succ d)
      (item u 0) (item u 1) (item u 2) (item u 3))
  · have u := prepend hj (prepend hv (prepend pos (prepend hg (by simp [Uses] : Uses (theory M x) []))))
    have fee := lower_charge (gradesAt a b I) (succ d) j (slotCount a.Q b) v
      (Common.one_le_succ _) (item u 0) (item u 1) (item u 2)
    exact close (maximal M x) u (le_congr fee.eqSymm (.eqRefl _) (item u 3))

#print axioms from_partner

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
