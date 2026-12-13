import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffScaled

/-! An actual coefficient at any index supplies the finite source sum used by the exponential integrality proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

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
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open ReplayLinear (fromEdge fromSum couplingAt couplingPriceAt gradesAt transposeInput tariffsAt)
open GradeBudget (partner)
open MinorSubst (degreeWord)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem from_coefficient (gen : Generated M x) (H b I e s r d j l G z c : PTm 1)
    (hp : prime a.p ∈ theory M x) (room : lt (pw a.p (entry a.edges e)) d ∈ theory M x)
    (he : lt e a.r ∈ theory M x) (hs : lt s a.Q ∈ theory M x)
    (hr : lt r b ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (hg : le (coefficientCharge a b I d j) G ∈ theory M x)
    (eq : (rem z a.p ≐ rem (c * edgeCoefficient a H b e s r d j l) a.p) ∈ theory M x) :
    fromSum a (theory M x) H b I G z := by
  let N := slotCount a.Q b
  let k := pw a.p (entry a.edges e)
  have nil : Uses (theory M x) [] := by simp [Uses]
  by_cases h : degreeWord d N j (succ k) ∈ theory M x
  · have ctx := prepend h nil
    have hj := close (maximal M x) ctx (degree_word_index _ _ _ _ (item ctx 0))
    have deg := close (maximal M x) ctx (item ctx 0).andE₂
    refine ⟨paidColumn,N,edgeData a H b e s r d j l c,?_,?_⟩
    · have u := prepend hp (prepend eq nil)
      exact close (maximal M x) u ((item u 1).eqTrans (paid_column_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (item u 0)))
    · intro v hv
      refine from_block a gen H b I e s r d j v l G _ c he hs hr hl hg hj deg hv ?_
      have u := prepend hp (prepend room (prepend hj (prepend hv (prepend hl (prepend deg nil)))))
      exact close (maximal M x) u (edge_summand a H b e s r d j v l c
        (item u 0) (item u 1) (item u 2) (item u 3) (item u 4) (item u 5))
  have miss : neg (degreeWord d N j (succ k)) ∈ theory M x := h
  refine ⟨paidColumn,zero,zero,?_,?_⟩
  · have u := prepend room (prepend miss (prepend eq nil))
    have off := edge_coefficient_off a H b e s r d j l (item u 0) (item u 1)
    exact close (maximal M x) u ((item u 2).eqTrans
      (congrAp2 remF ((mul_eq_zero_of_right off).eqTrans (sum_zero _ _).eqSymm) (.eqRefl _)))
  · intro v hv
    have u := prepend hv nil
    exact False.elim ((maximal M x).1 u (lt_zero_absurd _ (item u 0)))

#print axioms from_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
