import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionContract

/-! Read the retained product as a rational scalar before applying the filling matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open RationalGaussianEmbedding (embed embed_zero)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (P b l v : PTm 1)
    (hl : lt l a.degree ∈ theory M x)

def retainedScalar := fstT (a.maskedRetained (succ P) b l)

theorem retained_scalar_embed :
    (embed (inst2 (a.retainedScalar P b l) v (var 0)) ≐
      inst2 (a.maskedRetained (succ P) b l) v (var 0)) ∈ theory M x := by
  have e : inst2 (a.retainedScalar P b l) v (var 0) =
      fstT (inst2 (a.maskedRetained (succ P) b l) v (var 0)) := by
    simp only [retainedScalar,inst2,subst_fstT]
  rw [e]
  by_cases good : a.fullFits v ∈ theory M x
  · exact of_derivation (ipra_uses [a.masked_retained_good (succ P) b l v good])
      (scalar_roundtrip_of_eq Prf.hyp0)
  · exact of_derivation (ipra_uses [a.masked_retained_bad (succ P) b l v good])
      (scalar_roundtrip_of_eq (Prf.hyp0.eqTrans embed_zero.eqSymm))

include hp ok hl

theorem retained_scalar_agrees (hv : lt v a.fullWords ∈ theory M x) :
    agreesAt a.p (succ (succ P)) (inst2 (a.retainedScalar P b l) v (var 0))
      (inst2 (a.schurPolynomial a.pivotMatrix (a.projectedLift P b l) (var 0))
        v (var 0)) ∈ theory M x := by
  have e := a.retained_scalar_embed (M := M) (x := x) P b l v
  exact of_derivation (ipra_uses [e, a.retained_schur_agrees hp ok P b l v hl hv])
    (agrees_of_q_embed (q_agree_congr Prf.hyp0.eqSymm (.eqRefl _) Prf.hyp1))

#print axioms retained_scalar_embed
#print axioms retained_scalar_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
