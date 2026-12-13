import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripCoupling

/-! Transfer the exact charge of a contracted edge to a scalar multiple read modulo the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

def fromEdge (Ω : Set (Fm PTm 1)) (H b I G z : PTm 1) : Prop :=
  ∃ e s r A j l c : PTm 1,
    lt e a.r ∈ Ω ∧ lt s a.Q ∈ Ω ∧ lt r b ∈ Ω ∧ lt j (slotCount a.Q b) ∈ Ω ∧ lt l a.degree ∈ Ω ∧
    (totalDegree A (slotCount a.Q b) ≐ pw a.p (entry a.edges e)) ∈ Ω ∧
    le (couplingPriceAt a b I A j) G ∈ Ω ∧
    (rem z a.p ≐ rem (c * couplingAt a H b e s r A j l) a.p) ∈ Ω

theorem edge_grade (H b D I G z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hI : le I D ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (h : fromEdge a (theory M x) H b I G z) :
    gradedEquations a.p (pw a.p a.J) D I G z ∈ theory M x := by
  obtain ⟨e,s,r,A,j,l,c,he,hs,hr,hj,hl,deg,cost,eq⟩ := h
  have nil : Uses (theory M x) [] := by simp [Uses]
  have tail := prepend he (prepend hs (prepend hr (prepend hj (prepend hl (prepend deg nil)))))
  have u := prepend hp (prepend hI (prepend hb (prepend perm (prepend lim tail))))
  have law := close (maximal M x) u (coupling_grade a H b D I e s r A j l
    (item u 0) (item u 1) (item u 2) (item u 3) (item u 4) (item u 5)
    (item u 6) (item u 7) (item u 8) (item u 9) (item u 10))
  have v := prepend hp (prepend hI (prepend cost (prepend eq (prepend law nil))))
  exact close (maximal M x) v
    (transfer_grade a.p (pw a.p a.J) D I (couplingPriceAt a b I A j) (couplingAt a H b e s r A j l)
      G z c (item v 0) (item v 1) (item v 2) (item v 3) (item v 4))

#print axioms edge_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
