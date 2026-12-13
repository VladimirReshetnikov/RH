import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerContractionWitness

/-! Supply the exact partner and scalar for any chosen block of a powered edge. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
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

theorem from_block (gen : Generated M x) (H b I e s r d j v l G z c : PTm 1)
    (he : lt e a.r ∈ theory M x) (hs : lt s a.Q ∈ theory M x)
    (hr : lt r b ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (hg : le (coefficientCharge a b I d j) G ∈ theory M x)
    (hj : lt j (pw (succ d) (slotCount a.Q b)) ∈ theory M x)
    (deg : (totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐
      succ (pw a.p (entry a.edges e))) ∈ theory M x)
    (hv : lt v (slotCount a.Q b) ∈ theory M x)
    (eq : (rem z a.p ≐ rem (c * edgeBlock a H b e s r d j v l) a.p) ∈ theory M x) :
    fromEdge a (theory M x) H b I G z := by
  let N := slotCount a.Q b
  let A := degreeCounts (succ d) j N
  have nil : Uses (theory M x) [] := by simp [Uses]
  rcases digit_alternative (M := M) (x := x) A v with absent | pos
  · obtain ⟨u,hu,occupied⟩ := degree_witness gen A N _ deg
    refine from_partner a H b I e s r d j u l G z zero he hs hr hl hj deg hg hu occupied ?_
    have ctx := prepend eq (prepend absent nil)
    refine close (maximal M x) ctx ((item ctx 0).eqTrans (congrAp2 remF ?_ (.eqRefl _)))
    exact (mul_eq_zero_of_right (mul_eq_zero_of_left
      (Common.eqb_compl_zero_of_eq (item ctx 1)))).eqTrans (zero_mul _).eqSymm
  refine from_partner a H b I e s r d j v l G z c he hs hr hl hj deg hg hv pos ?_
  have ctx := prepend eq (prepend pos nil)
  refine close (maximal M x) ctx ((item ctx 0).eqTrans (congrAp2 remF (congrMul (.eqRefl _) ?_) (.eqRefl _)))
  exact (congrMul (Common.eqb_compl_one_of_ne (OrderTactics.ne_zero_of_one_le (item ctx 1)))
    (.eqRefl _)).eqTrans (one_mul _)

#print axioms from_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
