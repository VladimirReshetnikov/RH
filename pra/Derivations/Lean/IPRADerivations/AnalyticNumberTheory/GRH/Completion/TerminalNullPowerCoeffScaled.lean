import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerProductScaled

/-! Read one scaled summand directly from the transposed product modulo the residue prime. -/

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

def edgeData (H b e s r d j l c : PTm 1) :=
  paidData a.p a.degree a.S H (transposeInput a H (tariffsAt a b) b) d (slotCount a.Q b)
    b a.m s (partner a e s) r (pw a.p (entry a.edges e)) j l c

theorem edge_summand (H b e s r d j v l c : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p)
    (room : Γ ⊢[PRAAx] lt (pw a.p (entry a.edges e)) d)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) (slotCount a.Q b)))
    (hv : Γ ⊢[PRAAx] lt v (slotCount a.Q b)) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐
      succ (pw a.p (entry a.edges e))) :
    Γ ⊢[PRAAx] rem (inst2 paidColumn v (edgeData a H b e s r d j l c)) a.p ≐
      rem (c * edgeBlock a H b e s r d j v l) a.p := by
  have h := le_trans Common.one_le_two hp.andE₁
  have small := rem_of_multiple_precision _ _ _ (substitutedBlock a H b e s r d j v l)
    (pw_one_le h _) h ((pw_succ a.p H).eqTrans (mul_comm _ _))
  have value := substituted_block_at a H b e s r d j v l hp room hj hv hl degree
  unfold edgeData
  refine (congrAp2 remF (paid_column_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact rem_mul_congr (Common.pos_of_two_le hp.andE₁) (.eqRefl _)
    (small.eqSymm.eqTrans (congrAp2 remF value (.eqRefl _)))

#print axioms edge_summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
