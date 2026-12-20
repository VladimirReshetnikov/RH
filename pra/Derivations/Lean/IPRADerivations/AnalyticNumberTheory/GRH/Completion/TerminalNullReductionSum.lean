import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionModel

/-! At any model point, the signed sum for one site agrees with
the unreduced natural sum at each basis coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MaximalContexts (item prepend)
open HeckeColengthResidueSums (coordinateBody)
open GaussianRationalFubini (rowBody)
open GaussianRationalSyntheticBounds (natCode)
open RationalGaussianRealPart (embedBody)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x)
    (H v t : PTm 1) (fit : a.fullFits v ∈ theory M x)

include hp fit

theorem site_sum_agrees (s : PTm 1) (hs : lt s a.Q ∈ theory M x) :
    qAgrees a.p (succ H) (visibleNat (a.siteTotal H s v t))
      (GaussianRationalFubini.row (a.markedCell H) s a.base (pairT v (pairT t (var 0)))) ∈
      theory M x := by
  let A := embedBody (natCode (coordinateBody rowProductWeight transportBody))
  let B := rowBody (a.markedCell H)
  let z := pairT s (pairT v (pairT t (var 0 : PTm 1)))
  let L := (a.family s).size
  have data := ipra_uses [hp, hs, fit]
  have hv := retained_digit a.Q a.fullBase a.records v s (item data 2) (item data 1)
  have sum := sum_in_model A B a.p (succ H) L (a.siteTerms H s v t) z hp (by
    intro j hj
    have ctx := prepend hj data
    exact of_derivation ctx (a.projected_term_agrees H s v t j (item ctx 1) hv.wk (item ctx 0)))
  have ctx := prepend sum data
  apply of_derivation ctx
  have short := projected_row_short a.records a.fullBase (a.markedSamples H) s v t
    (var 0 : PTm 1) a.base (by simp only [slot_inst]; exact hv)
    (by simp only [slot_inst]; exact le_of_lt (tuple_base_at _ _ _ (item data 1)))
  rw [slot_inst] at short
  exact q_agree_congr (visible_sum _ _ _).eqSymm short.wk.eqSymm (item ctx 0)

#print axioms site_sum_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
