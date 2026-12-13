import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayGradeSum

/-! Combine different places, rows and lifted coordinates before charging a factor of a power. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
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

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- A coefficient of the coupling can combine many places and rows.
Only its reduction modulo the prime is needed by the graded test. -/
def fromSum (Ω : Set (Fm PTm 1)) (H b I G z : PTm 1) : Prop :=
  ∃ (f : PTm 2) (N y : PTm 1),
    (rem z a.p ≐ rem (ap2 (sumF f) N y) a.p) ∈ Ω ∧
    ∀ i : PTm 1, lt i N ∈ Ω → fromEdge a Ω H b I G (inst2 f i y)

theorem factor_grade (gen : Generated M x) (H b D I G z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hI : le I D ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (h : fromSum a (theory M x) H b I G z) :
    gradedEquations a.p (pw a.p a.J) D I G z ∈ theory M x := by
  obtain ⟨f,N,y,eq,rows⟩ := h
  exact sum_grade gen f a.p (pw a.p a.J) D I G z N y hp hI eq
    (fun i hi => edge_grade a H b D I G (inst2 f i y) hp hI hb perm lim (rows i hi))

#print axioms factor_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
