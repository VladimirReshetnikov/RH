import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRejectedMask
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionVisible

/-! The masked list is integral at the prime. For a comparison with
the Schur polynomial it suffices to handle valid retained words. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qzero subst_qzero)
open Primes (prime)
open RationalGaussianEmbedding (embed embed_zero)
open RationalGaussianRealPart (embed_congr)
open SpreadCodedPAdicIntegrality (qIntegral qIntegral_congr qDivisible_qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1) (H b l v : PTm 1)

theorem FamilyNetwork.masked_integral (hp : prime a.p ∈ theory M x) :
    qIntegral a.p (inst2 (a.maskedRetained H b l) v (var 0)) ∈ theory M x := by
  have use := prepend hp (by simp [Uses] : Uses (theory M x) [])
  by_cases fit : a.fullFits v ∈ theory M x
  · have ctx := prepend (a.masked_retained_good H b l v fit) use
    exact close (maximal M x) ctx (qIntegral_congr a.p (item ctx 0).eqSymm
      (visible_integral _ _ (item ctx 1)))
  · have ctx := prepend (a.masked_retained_bad H b l v fit) use
    exact close (maximal M x) ctx (qIntegral_congr a.p (item ctx 0).eqSymm
      (qDivisible_qzero _ zero (item ctx 1)))

theorem FamilyNetwork.masked_agreement (k : PTm 1) (f : ZB) (y : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (valid : a.fullFits v ∈ theory M x →
      qAgrees a.p k (visibleNat (entry
        (liftMul a.p a.degree a.S H (a.commonFactor H b) (a.retainedProduct H v)) l))
        (embed (inst2 (a.schurPolynomial a.pivotMatrix f y) v (var 0))) ∈ theory M x) :
    qAgrees a.p k (inst2 (a.maskedRetained H b l) v (var 0))
      (embed (inst2 (a.schurPolynomial a.pivotMatrix f y) v (var 0))) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  by_cases fit : a.fullFits v ∈ theory M x
  · have use := prepend (a.masked_retained_good H b l v fit) (prepend (valid fit) nil)
    exact close (maximal M x) use (q_agree_congr (item use 0).eqSymm (.eqRefl _) (item use 1))
  · have use := prepend hp (prepend (a.masked_retained_bad H b l v fit)
      (prepend (a.rejected_schur f y v fit) nil))
    exact close (maximal M x) use (q_agree_congr (item use 1).eqSymm
      ((embed_congr (item use 2)).eqTrans embed_zero).eqSymm (q_agree_self k _ (item use 0)))

#print axioms FamilyNetwork.masked_integral
#print axioms FamilyNetwork.masked_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
