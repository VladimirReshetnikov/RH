import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationPair

/-! The coordinate of the unscaled source vector agrees with the full grid contraction. No division by the interpolation denominators is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorAxis (setup)
open GaussianRationalFubini (rowSumBody)
open HeckeColengthResidueSums (weightedVector weighted_vector_at)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def unscaled (P b T d J z : PTm 1) :=
  weightedVector (rows a P T d J z) (VectorJet.samples a (succ P) b)
    (pw a.p (succ P)) a.degree a.fullWords (var 0)

def expanded (P b l T d z : PTm 1) :=
  contraction (matrix a T d z) a.records a.Q (MinorLift.transform a (succ P) b l)
    a.degree (succ (MinorLift.horizon a))

theorem coordinate_agrees (g : Generated M x) (P b l T d J z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (h : setup T a.records a.Q ∈ theory M x) (ok : MinorSite.valid a.records a.Q ∈ theory M x)
    (wide : le (extent a T d) J ∈ theory M x) :
    qAgrees a.p (succ P) (visibleNat (entry (unscaled a P b T d J z) l))
      (expanded a P b l T d z) ∈ theory M x := by
  let A := productBody a P b T d J z
  let B := rowSumBody grid
  let p := pairT (var 0 : PTm 1) l
  let q := pairT (nodes a) (axis a P b l T d z)
  have sum := sum_in_model g A B a.p (succ P) a.fullWords p q hp (by
    intro v hv
    have ctx := ipra_uses [hp, hl, h, ok, hv, wide]
    exact of_derivation ctx (word_agrees a P b l T d J z v (item ctx 0) (item ctx 1)
      (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)))
  have use := ipra_uses [hp, hl, sum]
  apply of_derivation use
  have first := weighted_vector_at (rows a P T d J z) (VectorJet.samples a (succ P) b)
    (pw a.p (succ P)) a.degree a.fullWords (var 0) l (item use 1)
  refine q_agree_trans (item use 0) (visible_remainder _ _ _ _ (item use 0) first) ?_
  refine q_agree_congr (visible_sum _ _ _).eqSymm
    (GaussianRationalFubini.fubini grid a.fullWords (nodes a) (axis a P b l T d z)) ?_
  exact item use 2

#print axioms coordinate_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
