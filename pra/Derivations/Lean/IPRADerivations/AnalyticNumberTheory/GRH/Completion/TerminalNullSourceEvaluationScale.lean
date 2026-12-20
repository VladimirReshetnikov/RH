import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridMatch

/-! Restore the outside scalar after the exact grid exchange. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (width)
open GaussianRationalHorner (qmul)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem scaled_coordinate (g : Generated M x) (P b l T d c J z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (h : setup T a.records a.Q ∈ theory M x) (ok : MinorSite.valid a.records a.Q ∈ theory M x)
    (wide : le (extent a T d) J ∈ theory M x) :
    qAgrees a.p (succ P)
      (visibleNat (entry (VectorGrid.sourceValue a P b (fillings T a.records a.Q)
        (width a.records a.Q) d c J z) l))
      (qmul (visibleNat c) (expanded a P b l T d z)) ∈ theory M x := by
  have base := coordinate_agrees a g P b l T d J z hp hl h ok wide
  have use := ipra_uses [hp, hl, base]
  apply of_derivation use
  have pr := item use 0
  have e := HeckeColengthResidueSums.scalar_vector_at (pw a.p (succ P)) a.degree c
    (unscaled a P b T d J z) l (item use 1)
  refine q_agree_trans pr (visible_remainder _ _ _ _ pr e) ?_
  exact q_agree_natural_mul pr (q_agree_self _ _ pr) (item use 2)

#print axioms scaled_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
