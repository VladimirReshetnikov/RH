import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyEstimate

/-! Compare the projected coefficient before applying any derivative weights. Reserve enough digits for the entire table of denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalRateAccount (item)
open Primes (prime)
open RationalArithmetic (multiply)
open SpreadCodedPAdicIntegrality (sDivisible_congr_exp)
open RationalIntegerNormalization (normalize)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def coefficientAccuracy (Ω : Set (Fm PTm 1)) (P b l S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    agreesAt a.p (succ P)
      (multiply (normalize (ZT.ofNat c) one) (fstT (a.projectedCoefficient P b l K j)))
      (RationalFiniteFubini.column (TerminalJetChain.first (slotPolynomial a.Q b S V r) Z)
        j (slotTerms b S V r) (var 0)) ∈ Ω

theorem sufficient_precision (hp : prime a.p ∈ theory M x) (H b l S V r : PTm 1)
    (K Z : PTm 3) (F : PTm 2) (J c : PTm 1)
    (h : a.coefficientAccuracy (theory M x) (H + guardDigits a.p F J) b l S V r K Z J c) :
    a.weightedAccuracy (theory M x) H (H + guardDigits a.p F J) b l S V r K Z F J c := by
  intro j hj
  have ctx := ipra_uses [hp, hj, h j hj]
  apply of_derivation ctx
  refine weight_agreement a.p H (guardDigits a.p F J) _ _ _ (item ctx 0)
    (guard_covers _ _ _ _ (item ctx 1)) ?_
  exact sDivisible_congr_exp _ _ (succ_add _ _).eqSymm (item ctx 2)

#print axioms sufficient_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
